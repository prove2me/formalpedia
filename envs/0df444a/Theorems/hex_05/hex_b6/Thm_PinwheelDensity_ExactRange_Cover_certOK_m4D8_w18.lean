-- Prove2me | Theorems.hex_05.hex_b6.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4D8_w18
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m4D8_w18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:18.338006+00:00
-- url     : https://prove2.me/theorems/05b69507-3fb7-53fb-8677-d691f4fac416
-- title:
--   Certificate check: words of m4D8, group 18
-- statement:
--   Every cyclic word stored in group 18 of the certificate data for the covering m4D8 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m4D8.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_be.hex_f2.Def_PinwheelDensity_ExactRange_Cert_m4D8_w18

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m4D8_w18 :
    btOK certM4D8W18 = true := by sorry

end PinwheelDensity.ExactRange.Cover
