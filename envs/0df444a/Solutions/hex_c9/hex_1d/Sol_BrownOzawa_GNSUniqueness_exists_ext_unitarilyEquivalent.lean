-- Prove2me | solution 1 for BrownOzawa.GNSUniqueness.exists_ext_unitarilyEquivalent
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:12:23.249955+00:00
-- url     : https://prove2.me/submissions/9d74cb71-cf2f-4692-8958-68b2c9fbfd08

import Definitions.hex_17.hex_94.Def_BrownOzawa_GNSUniqueness
import Mathlib

/-!
# Uniqueness of GNS representations (Brown–Ozawa, Proposition 1.2.3)

Let `f` be a positive linear functional on a unital C⋆-algebra `A`, let `A₀ ⊆ A` be a norm-dense
⋆-subalgebra and `ρ : A₀ → 𝔹(H)` a ⋆-homomorphism, and suppose there is a vector `v ∈ H` with
`ρ(A₀) v` dense in `H` and `f(x) = ⟨ρ(x) v, v⟩` for `x ∈ A₀`. Then:

* `BrownOzawa.GNSUniqueness.ext`: `ρ` extends to a representation `π : A → 𝔹(H)`, and
  `f(a) = ⟨π(a) v, v⟩` for every `a ∈ A`;
* `BrownOzawa.GNSUniqueness.unitary`: `π` is unitarily equivalent to the GNS representation
  `π_f` on `L²(A, f)`, through a unitary `U : L²(A, f) → H` with `U â = π(a) v`.

The book states this for a state `f`; positivity is all the proof uses. As in the book, `U` is
first defined on the dense subspace `Â₀` and checked to be isometric. Here the order is reversed:
`ρ` is first shown to be contractive (`‖ρ(x) ρ(y) v‖ ≤ ‖x‖ ‖ρ(y) v‖`), extended to `A` by
continuity, and `U` is then defined on all of `Â`.
-/

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap UniformSpace

noncomputable section

namespace BrownOzawa.GNSUniqueness





variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (f : A →ₚ[ℂ] ℂ) {A₀ : StarSubalgebra ℂ A} (ρ : A₀ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)



variable {f ρ v}



























/-! ### The unitary `U : L²(A, f) → H` -/





theorem unitary_apply_coe (h : Hyp f ρ v) (a : A) :
    unitary h ((f.toPreGNS a : f.PreGNS) : f.GNS) = ext f ρ v h a v := by
  change (liFromCompletion (U₀ h)) _ = _
  rw [liFromCompletion_apply_coe]
  rfl

/-- `U` intertwines `π_f` and `π`: `U π_f(a) = π(a) U`. -/
theorem unitary_comp (h : Hyp f ρ v) (a : A) (w : f.GNS) :
    unitary h (f.gnsStarAlgHom a w) = ext f ρ v h a (unitary h w) := by
  induction w using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    have h1 : f.gnsStarAlgHom a x = ((f.toPreGNS (a * f.ofPreGNS x) : f.PreGNS) : f.GNS) := by
      simp [PositiveLinearMap.gnsStarAlgHom_apply]
    have h2 : (x : f.GNS) = ((f.toPreGNS (f.ofPreGNS x) : f.PreGNS) : f.GNS) := rfl
    rw [h1, unitary_apply_coe, h2, unitary_apply_coe, map_mul, clm_mul_apply]

end BrownOzawa.GNSUniqueness
end

/-!
# Uniqueness of GNS representations (Brown–Ozawa, Proposition 1.2.3)

Let `f` be a positive linear functional on a unital C⋆-algebra `A`, let `A₀ ⊆ A` be a norm-dense
⋆-subalgebra and `ρ : A₀ → 𝔹(H)` a ⋆-homomorphism, and suppose there is a vector `v ∈ H` with
`ρ(A₀) v` dense in `H` and `f(x) = ⟨ρ(x) v, v⟩` for `x ∈ A₀`. Then:

* `BrownOzawa.GNSUniqueness.ext`: `ρ` extends to a representation `π : A → 𝔹(H)`, and
  `f(a) = ⟨π(a) v, v⟩` for every `a ∈ A`;
* `BrownOzawa.GNSUniqueness.unitary`: `π` is unitarily equivalent to the GNS representation
  `π_f` on `L²(A, f)`, through a unitary `U : L²(A, f) → H` with `U â = π(a) v`.

The book states this for a state `f`; positivity is all the proof uses. As in the book, `U` is
first defined on the dense subspace `Â₀` and checked to be isometric. Here the order is reversed:
`ρ` is first shown to be contractive (`‖ρ(x) ρ(y) v‖ ≤ ‖x‖ ‖ρ(y) v‖`), extended to `A` by
continuity, and `U` is then defined on all of `Â`.
-/

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap UniformSpace

noncomputable section

section
open BrownOzawa.GNSUniqueness

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (f : A →ₚ[ℂ] ℂ) {A₀ : StarSubalgebra ℂ A} (ρ : A₀ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)

variable {f ρ v}

/-! ### The unitary `U : L²(A, f) → H` -/
theorem solution (h : Hyp f ρ v) :
    ∃ π : A →⋆ₐ[ℂ] (H →L[ℂ] H), (∀ x : A₀, π x = ρ x) ∧ (∀ a, f a = ⟪v, π a v⟫_ℂ) ∧
      ∃ U : f.GNS ≃ₗᵢ[ℂ] H, ∀ a w, U (f.gnsStarAlgHom a w) = π a (U w) :=
  ⟨ext f ρ v h, ext_coe h, map_eq_inner_ext h, unitary h, unitary_comp h⟩
