-- Prove2me | Theorems.hex_3a.hex_1d.Thm_Nikodym_LowerBound_finrank_quotient_pow_idealOfVars
-- name    : Nikodym.LowerBound.finrank_quotient_pow_idealOfVars
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:17:53.467375+00:00
-- url     : https://prove2.me/theorems/3a1d0a8d-270f-43d5-a31d-1cb3cb95c84e
-- title:
--   Lower Bound: finrank quotient pow ideal Of Vars
-- statement:
--   Blueprint F03: for `r ≥ 1`, the monomials of degree `< r` form a basis of `P_d ⧸ 𝔪₀ ^ r`, so
--   `dim_K (P_d ⧸ 𝔪₀ ^ r) = (r - 1 + d).choose d`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L253-L276
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L253-L276

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.finrank_quotient_pow_idealOfVars {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank K (MvPolynomial (Fin d) K ⧸ idealOfVars (Fin d) K ^ r) =
      (r - 1 + d).choose d := by sorry
