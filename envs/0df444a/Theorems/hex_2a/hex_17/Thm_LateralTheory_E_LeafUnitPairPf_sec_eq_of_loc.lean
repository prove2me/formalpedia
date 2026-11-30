-- Prove2me | Theorems.hex_2a.hex_17.Thm_LateralTheory_E_LeafUnitPairPf_sec_eq_of_loc
-- name    : LateralTheory.E.LeafUnitPairPf.sec_eq_of_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:39:55.344449+00:00
-- url     : https://prove2.me/theorems/2a179ded-ce4b-5e2f-8bae-4fc7904f445d
-- title:
--   Leaf Unit Pair Pf: sec eq of loc
-- statement:
--   The Leaf Unit Pair Pf construction uses the sec eq of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitPairPf.lean#L28-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitPairPf.lean#L28-L43

import Definitions.hex_08.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRingUnitPf
import Definitions.hex_0b.hex_bd.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitPairPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitPairPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafRingUnitPf

theorem LateralTheory.E.LeafUnitPairPf.sec_eq_of_loc {R : Type} [CommRing R] (F : Shv R) {U : Scheme.{0}} (x y : Sec F U)
    (h : Loc U fun V g => Sec.res g x = Sec.res g y) : x = y := by sorry
