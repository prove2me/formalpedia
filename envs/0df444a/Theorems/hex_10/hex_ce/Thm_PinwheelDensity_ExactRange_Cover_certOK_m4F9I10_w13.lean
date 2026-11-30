-- Prove2me | Theorems.hex_10.hex_ce.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I10_w13
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:55:41.255353+00:00
-- url     : https://prove2.me/theorems/10ce71c4-da97-5f31-9de6-d6bd22655e8a
-- title:
--   Certificate check: words of m4F9I10, group 13
-- statement:
--   Every cyclic word stored in group 13 of the certificate data for the covering m4F9I10 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m4F9I10.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_72.hex_2a.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w13

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m4F9I10_w13 :
    btOK certM4F9I10W13 = true := by sorry

end PinwheelDensity.ExactRange.Cover
