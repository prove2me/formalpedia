-- Prove2me | Theorems.hex_36.hex_26.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p6_w137
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w137
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:16:43.001014+00:00
-- url     : https://prove2.me/theorems/362610ac-4b67-5f79-a206-dd7db76ba8fb
-- title:
--   Certificate check: words of m5D9p6, group 137
-- statement:
--   Every cyclic word stored in group 137 of the certificate data for the covering m5D9p6 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m5D9p6.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_55.hex_c9.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w137

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m5D9p6_w137 :
    btOK certM5D9p6W137 = true := by sorry

end PinwheelDensity.ExactRange.Cover
