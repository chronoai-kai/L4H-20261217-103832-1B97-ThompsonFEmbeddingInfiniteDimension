import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.PresentedGroup

def thompsonRelations : Set (FreeGroup Bool) :=
  let x : FreeGroup Bool := FreeGroup.of false
  let y : FreeGroup Bool := FreeGroup.of true
  let comm := fun u v : FreeGroup Bool => u * v * u⁻¹ * v⁻¹
  {comm y (x * y * (x ^ 2)⁻¹), comm y (x ^ 2 * y * (x ^ 3)⁻¹)}

abbrev ThompsonF := PresentedGroup thompsonRelations

abbrev integralGroupRing (G : Type) [Group G] := MonoidAlgebra ℤ G

def hasInfiniteResolution (G : Type) [Group G] : Prop :=
  let R := integralGroupRing G
  let aug := MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)
  ∃ r : ℕ → ℕ,
    let C := fun n : ℕ => Fin (r n) → R
    ∃ (b : C 0 →ₗ[R] R) (d : ∀ n : ℕ, C (n + 1) →ₗ[R] C n),
      (∀ x : R, x ∈ LinearMap.range b ↔ aug x = 0) ∧
      LinearMap.range (d 0) = LinearMap.ker b ∧
      (∀ n : ℕ, LinearMap.range (d (n + 1)) = LinearMap.ker (d n)) ∧
      (¬ Module.Projective R (LinearMap.range b)) ∧
      (∀ n : ℕ, ¬ Module.Projective R (LinearMap.range (d n)))

def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G],
    (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) →
    Group.IsFinitelyPresented G → hasInfiniteResolution G →
    ∃ f : ThompsonF →* G, Function.Injective f