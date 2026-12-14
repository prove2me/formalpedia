-- Prove2me | solution 1 for BrownOzawa.cstarMatrix_nonneg_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:11:21.17055+00:00
-- url     : https://prove2.me/submissions/56c5cba6-815d-4b9a-b589-9b8dc206a3df

import Definitions.hex_6f.hex_87.Def_BrownOzawa_IntoMatrices
import Definitions.hex_e5.hex_c1.Def_BrownOzawa_Choi
import Mathlib

/-!
# Completely positive maps into matrix algebras (Brown–Ozawa, Proposition 1.5.14)

For a linear map `φ : A → Mₙ(ℂ)` define the functional `φ̂ : Mₙ(A) → ℂ`,
`φ̂([aᵢⱼ]) = ∑ᵢⱼ φ(aᵢⱼ)ᵢⱼ`. Then `φ` is completely positive iff `φ̂` is positive
(`BrownOzawa.exists_cp_iff_hat_nonneg`).

The book's proof of the "if" direction uses the GNS representation of `φ̂`. The proof here is
algebraic. A matrix `X ∈ Mₖ(Mₙ(ℂ))` is positive iff `∑ v̄ₚᵢ (Xₚq)ᵢⱼ v_qj ≥ 0` for all vectors `v`
(`BrownOzawa.cstarMatrix_nonneg_iff`, through `Mₖ(Mₙ(ℂ)) ≅ M_{k×n}(ℂ)`). For `M = s⋆s ∈ Mₖ(A)`
that sum for `φₖ(M)` equals `φ̂(Y)` with `Y = ∑ₗ [tₗᵢ⋆ tₗⱼ]ᵢⱼ ≥ 0`, `tₗᵢ = ∑ₚ vₚᵢ sₗₚ`.
-/

open scoped CStarAlgebra ComplexOrder MatrixOrder

noncomputable section

namespace BrownOzawa

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

/-! ### `Mₖ(Mₙ(ℂ)) ≅ M_{k×n}(ℂ)` as ordered ⋆-rings -/



/-- Ported from newer Mathlib (`Matrix.posSemidef_iff_dotProduct_mulVec_of_complex`). -/
lemma posSemidef_iff_dotProduct_mulVec_of_complex' {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} : A.PosSemidef ↔ ∀ x : n → ℂ, 0 ≤ dotProduct (star x) (Matrix.mulVec A x) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  have hr : starRingEnd ℂ (dotProduct (star (WithLp.ofLp v)) (Matrix.mulVec A (WithLp.ofLp v))) =
      dotProduct (star (WithLp.ofLp v)) (Matrix.mulVec A (WithLp.ofLp v)) :=
    Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (h _)).2.symm
  have e : inner ℂ (Matrix.toEuclideanLin A v) v =
      starRingEnd ℂ (dotProduct (star (WithLp.ofLp v)) (Matrix.mulVec A (WithLp.ofLp v))) := by
    rw [← inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [e, hr, hr]

end BrownOzawa
end

/-!
# Completely positive maps into matrix algebras (Brown–Ozawa, Proposition 1.5.14)

For a linear map `φ : A → Mₙ(ℂ)` define the functional `φ̂ : Mₙ(A) → ℂ`,
`φ̂([aᵢⱼ]) = ∑ᵢⱼ φ(aᵢⱼ)ᵢⱼ`. Then `φ` is completely positive iff `φ̂` is positive
(`BrownOzawa.exists_cp_iff_hat_nonneg`).

The book's proof of the "if" direction uses the GNS representation of `φ̂`. The proof here is
algebraic. A matrix `X ∈ Mₖ(Mₙ(ℂ))` is positive iff `∑ v̄ₚᵢ (Xₚq)ᵢⱼ v_qj ≥ 0` for all vectors `v`
(`BrownOzawa.cstarMatrix_nonneg_iff`, through `Mₖ(Mₙ(ℂ)) ≅ M_{k×n}(ℂ)`). For `M = s⋆s ∈ Mₖ(A)`
that sum for `φₖ(M)` equals `φ̂(Y)` with `Y = ∑ₗ [tₗᵢ⋆ tₗⱼ]ᵢⱼ ≥ 0`, `tₗᵢ = ∑ₚ vₚᵢ sₗₚ`.
-/

open scoped CStarAlgebra ComplexOrder MatrixOrder

noncomputable section

section
open BrownOzawa

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

/-! ### `Mₖ(Mₙ(ℂ)) ≅ M_{k×n}(ℂ)` as ordered ⋆-rings -/
theorem solution (X : CStarMatrix k k (CStarMatrix n n ℂ)) :
    0 ≤ X ↔ ∀ v : k → n → ℂ,
      0 ≤ ∑ p, ∑ q, ∑ i, ∑ j, star (v p i) * X p q i j * v q j := by
  have h0 : 0 ≤ X ↔ 0 ≤ flattenEquiv X := by
    rw [← map_zero (flattenEquiv (k := k) (n := n))]
    exact (map_le_map_iff flattenEquiv).symm
  rw [h0, Matrix.nonneg_iff_posSemidef, posSemidef_iff_dotProduct_mulVec_of_complex']
  have key : ∀ x : k × n → ℂ, dotProduct (star x) (Matrix.mulVec (flattenEquiv X) x) =
      ∑ p, ∑ q, ∑ i, ∑ j, star (x (p, i)) * X p q i j * x (q, j) := by
    intro x
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum, Pi.star_apply,
      mul_assoc]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm]
    rfl
  simp only [key]
  exact ⟨fun h v => h (Function.uncurry v), fun h x => h (Function.curry x)⟩
