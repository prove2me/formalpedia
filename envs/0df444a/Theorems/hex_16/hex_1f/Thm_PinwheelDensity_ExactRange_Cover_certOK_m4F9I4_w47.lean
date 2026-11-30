-- Prove2me | Theorems.hex_16.hex_1f.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I4_w47
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w47
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:29.236823+00:00
-- url     : https://prove2.me/theorems/161f1fbe-d3c3-56fc-a9b5-5e18823106f3
-- title:
--   Certificate check: words of m4F9I4, group 47
-- statement:
--   Every cyclic word stored in group 47 of the certificate data for the covering m4F9I4 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m4F9I4.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_86.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w47

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m4F9I4_w47 :
    btOK certM4F9I4W47 = true := by sorry

end PinwheelDensity.ExactRange.Cover
