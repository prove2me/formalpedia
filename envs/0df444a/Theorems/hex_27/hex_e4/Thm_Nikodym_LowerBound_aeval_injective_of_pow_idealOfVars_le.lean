-- Prove2me | Theorems.hex_27.hex_e4.Thm_Nikodym_LowerBound_aeval_injective_of_pow_idealOfVars_le
-- name    : Nikodym.LowerBound.aeval_injective_of_pow_idealOfVars_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:46.764992+00:00
-- url     : https://prove2.me/theorems/27e4f13a-ec2d-47cc-b7a6-b5815ac3eebd
-- title:
--   Lower Bound: aeval injective of pow ideal Of Vars le
-- statement:
--   Blueprint A02.g: **injectivity of the linear normalization.** If `𝔪ₙ ^ N ≤ J ⊔ (y)` for `s`
--   linear forms `y` with `s ≤ quotDim J`, then `MvPolynomial.aeval (mk J ∘ y)` is injective: `Q ⧸ J`
--   is finite, hence integral, over its image `S ⧸ ker`, so `dim (S ⧸ ker) = quotDim J ≥ s`; a nonzero
--   kernel would force `dim (S ⧸ ker) + 1 ≤ dim S = s`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L476-L523
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L476-L523

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
set_option synthInstance.maxHeartbeats 80000

theorem Nikodym.LowerBound.aeval_injective_of_pow_idealOfVars_le {J : Ideal (MvPolynomial (Fin n) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s : ℕ} (hs : s ≤ quotDim J)
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1) {N : ℕ}
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y)) :
    Function.Injective (MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk J (y i)) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin n) K ⧸ J) := by sorry
