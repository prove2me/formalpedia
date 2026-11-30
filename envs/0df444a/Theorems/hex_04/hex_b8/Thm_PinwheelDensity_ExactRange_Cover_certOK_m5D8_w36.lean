-- Prove2me | Theorems.hex_04.hex_b8.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D8_w36
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m5D8_w36
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:41:45.954132+00:00
-- url     : https://prove2.me/theorems/04b8620a-89db-54d7-a8df-e587788b28b8
-- title:
--   Certificate check: words of m5D8, group 36
-- statement:
--   Every cyclic word stored in group 36 of the certificate data for the covering m5D8 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m5D8.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_44.hex_28.Def_PinwheelDensity_ExactRange_Cert_m5D8_w36

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m5D8_w36 :
    btOK certM5D8W36 = true := by sorry

end PinwheelDensity.ExactRange.Cover
