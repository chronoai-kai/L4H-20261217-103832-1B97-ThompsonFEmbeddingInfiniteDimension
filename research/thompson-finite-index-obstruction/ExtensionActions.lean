import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

namespace ThompsonExtension

variable {A G : Type*} [CommGroup A] [Group G]

/-- Automorphisms fixing a subgroup pointwise and fixing the quotient commute.
The quotient condition is expressed by each element's displacement in the subgroup. -/
theorem commute_of_fix_subgroup_and_quotient (T : Subgroup A) (f g : MulAut A)
    (fixF : ∀ a ∈ T, f a = a) (fixG : ∀ a ∈ T, g a = a)
    (modF : ∀ a, f a * a⁻¹ ∈ T) (modG : ∀ a, g a * a⁻¹ ∈ T) :
    f * g = g * f := by
  ext a
  change f (g a) = g (f a)
  calc
    f (g a) = f ((g a * a⁻¹) * a) := by simp
    _ = (g a * a⁻¹) * f a := by rw [map_mul, fixF _ (modG a)]
    _ = (f a * a⁻¹) * g a := by ac_rfl
    _ = g ((f a * a⁻¹) * a) := by rw [map_mul, fixG _ (modF a)]
    _ = g (f a) := by simp

/-- A perfect group acting trivially on both layers acts trivially on the abelian group. -/
theorem perfect_action_trivial [Group.IsPerfect G] (T : Subgroup A) (act : G →* MulAut A)
    (fixLayer : ∀ g a, a ∈ T → act g a = a)
    (fixQuotient : ∀ g a, act g a * a⁻¹ ∈ T) :
    ∀ g a, act g a = a := by
  have commutatorInKernel : commutator G ≤ act.ker := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro g _ h _
    rw [MonoidHom.mem_ker]
    simp only [commutatorElement_def, map_mul, map_inv]
    rw [commute_of_fix_subgroup_and_quotient T (act g) (act h)
      (fixLayer g) (fixLayer h) (fixQuotient g) (fixQuotient h)]
    group
  intro g a
  have hact : act g = 1 := commutatorInKernel Group.IsPerfect.mem_commutator
  exact DFunLike.congr_fun hact a

variable {E Q : Type*} [Group E] [Group Q]

/-- Correct a lift inducing an inner action on the kernel by a kernel element. -/
theorem centralizingLift_of_inner (π : E →* Q) (e n : E) (hn : n ∈ π.ker)
    (inner : ∀ k ∈ π.ker, e * k * e⁻¹ = n * k * n⁻¹) :
    ∃ c : Subgroup.centralizer (π.ker : Set E), π c = π e := by
  have centralizes : n⁻¹ * e ∈ Subgroup.centralizer (π.ker : Set E) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro k hk
    have conjugation : (n⁻¹ * e) * k * (n⁻¹ * e)⁻¹ = k := by
      calc
        _ = n⁻¹ * (e * k * e⁻¹) * n := by group
        _ = k := by rw [inner k hk]; group
    calc
      k * (n⁻¹ * e) = ((n⁻¹ * e) * k * (n⁻¹ * e)⁻¹) * (n⁻¹ * e) := by rw [conjugation]
      _ = (n⁻¹ * e) * k := by group
  refine ⟨⟨n⁻¹ * e, centralizes⟩, ?_⟩
  change π (n⁻¹ * e) = π e
  simp [MonoidHom.mem_ker.mp hn]

/-- On the centralizer of the kernel the restriction of the quotient map has central kernel. -/
theorem centralizer_kernel_le_center (π : E →* Q) :
    (π.comp (Subgroup.centralizer (π.ker : Set E)).subtype).ker ≤
      Subgroup.center (Subgroup.centralizer (π.ker : Set E)) := by
  intro e he
  apply Subgroup.mem_center_iff.mpr
  intro c
  apply Subtype.ext
  have he' : (e : E) ∈ π.ker := he
  exact (Subgroup.mem_centralizer_iff.mp c.property _ he').symm

end ThompsonExtension

#print axioms ThompsonExtension.perfect_action_trivial
#print axioms ThompsonExtension.centralizingLift_of_inner
#print axioms ThompsonExtension.centralizer_kernel_le_center
