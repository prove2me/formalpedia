-- Prove2me | Theorems.hex_08.hex_3c.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p4_w90
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w90
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:07:45.535181+00:00
-- url     : https://prove2.me/theorems/083c2c89-0b6c-51c0-b38e-115653b56aef
-- title:
--   Certificate check: words of m5D9p4, group 90
-- statement:
--   Every cyclic word stored in group 90 of the certificate data for the covering m5D9p4 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m5D9p4.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_0d.hex_51.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w90

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m5D9p4_w90 :
    btOK certM5D9p4W90 = true := by sorry

end PinwheelDensity.ExactRange.Cover
