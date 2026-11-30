-- Prove2me | Theorems.hex_13.hex_0f.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I3b_w21
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w21
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:30:21.502503+00:00
-- url     : https://prove2.me/theorems/130fcad1-1add-4b76-a34e-a63ad35c3e39
-- title:
--   Certificate check: words of m4F9I3b, group 21
-- statement:
--   Every cyclic word stored in group 21 of the certificate data for the covering m4F9I3b dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m4F9I3b.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e8.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w21

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m4F9I3b_w21 :
    btOK certM4F9I3bW21 = true := by sorry

end PinwheelDensity.ExactRange.Cover
