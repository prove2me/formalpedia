-- Prove2me | Theorems.hex_25.hex_0e.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I5_w13
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:21.461941+00:00
-- url     : https://prove2.me/theorems/250ee8a0-6cdc-5d70-b27b-806b990538ec
-- title:
--   Certificate check: words of m4F9I5, group 13
-- statement:
--   Every cyclic word stored in group 13 of the certificate data for the covering m4F9I5 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m4F9I5.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_16.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w13

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m4F9I5_w13 :
    btOK certM4F9I5W13 = true := by sorry

end PinwheelDensity.ExactRange.Cover
