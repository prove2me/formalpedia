-- Prove2me | Theorems.hex_07.hex_d6.Thm_Nikodym_LowerBound_restrictionSpace_mono
-- name    : Nikodym.LowerBound.restrictionSpace_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:49:40.212865+00:00
-- url     : https://prove2.me/theorems/07d6f1a6-e30b-5405-9f6a-f5b15f8a7aa7
-- title:
--   Lower Bound: restriction Space mono
-- statement:
--   Blueprint F02: `V_I(t)` increases with `t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L87-L89
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L87-L89

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}

theorem Nikodym.LowerBound.restrictionSpace_mono {s t : ℕ} (h : s ≤ t) :
    restrictionSpace I s ≤ restrictionSpace I t := by sorry
