-- Prove2me | Theorems.hex_15.hex_b2.Thm_Nikodym_LowerBound_eq_idealOfVars_of_quotDim_eq_zero
-- name    : Nikodym.LowerBound.eq_idealOfVars_of_quotDim_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:17:16.164982+00:00
-- url     : https://prove2.me/theorems/15b2e641-a2bf-5802-b213-f402d4fed8c3
-- title:
--   Lower Bound: eq ideal Of Vars of quot Dim eq zero
-- statement:
--   Blueprint A02.b: a prime `p ≤ 𝔪ₙ` with `quotDim p = 0` equals `𝔪ₙ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L170-L176
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L170-L176

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}

theorem Nikodym.LowerBound.eq_idealOfVars_of_quotDim_eq_zero {p : Ideal (MvPolynomial (Fin n) K)} [p.IsPrime]
    (hp : p ≤ idealOfVars (Fin n) K) (h0 : quotDim p = 0) : p = idealOfVars (Fin n) K := by sorry
