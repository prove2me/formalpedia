-- Prove2me | Theorems.hex_03.hex_ae.Thm_GM_mckay_decomposition_high
-- name    : GM.mckay_decomposition_high
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T20:58:23.102412+00:00
-- url     : https://prove2.me/theorems/03ae5e4d-23bf-5a5f-afe3-4fcb1b2211d7
-- title:
--   The higher McKay decompositions, both alternatives included
-- statement:
--   The higher McKay decompositions, including both alternatives: 864299970 = 2r1 + 2r2 + r3 + r4; 20245856256 = 3r1 + 3r2 + r3 + 2r4 + r5 = 2r1 + 3r2 + 2r3 + r4 + r6; and 333202640600 = 5r1 + 5r2 + 2r3 + 3r4 + 2r5 + r7 = 4r1 + 5r2 + 3r3 + 2r4 + r5 + r6 + r7. Both alternatives are asserted, since '(Since there can be several linear relations between the rn, such as r1-r3+r4+r5-r6=0, the representation may be in more than one way.)' - the lower-weight pieces of the graded monster representation decompose into irreducibles, not necessarily uniquely.
-- source:
--   Wikipedia, Monstrous moonshine (section Generalized moonshine) and List of unsolved problems in mathematics, https://en.wikipedia.org/wiki/Monstrous_moonshine , https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics (source of the quoted statements, reproduced verbatim in the definition file) ('864299970=2r1+2r2+r3+r4', '20245856256=3r1+3r2+r3+2r4+r5=2r1+3r2+2r3+r4+r6', '333202640600=5r1+5r2+2r3+3r4+2r5+r7=4r1+5r2+3r3+2r4+r5+r6+r7', 'the representation may be in more than one way')

import Mathlib
import Definitions.hex_ec.hex_a5.Def_GM

/-!
The higher McKay decompositions, including both alternative decompositions of the q⁴
and q⁵ coefficients — "the representation may be in more than one way":
"864299970=2r1+2r2+r3+r4", "20245856256=3r1+3r2+r3+2r4+r5=2r1+3r2+2r3+r4+r6",
"333202640600=5r1+5r2+2r3+3r4+2r5+r7=4r1+5r2+3r3+2r4+r5+r6+r7".
-/

namespace GM

theorem mckay_decomposition_high :
    GM.jCoeff 3 = 2 * 1 + 2 * 196883 + 21296876 + 842609326
    ∧ GM.jCoeff 4 = 3 * 1 + 3 * 196883 + 21296876 + 2 * 842609326 + 18538750076
    ∧ GM.jCoeff 4 = 2 * 1 + 3 * 196883 + 2 * 21296876 + 842609326 + 19360062527
    ∧ GM.jCoeff 5 = 5 * 1 + 5 * 196883 + 2 * 21296876 + 3 * 842609326
        + 2 * 18538750076 + 293553734298
    ∧ GM.jCoeff 5 = 4 * 1 + 5 * 196883 + 3 * 21296876 + 2 * 842609326
        + 18538750076 + 19360062527 + 293553734298 := by sorry

end GM
