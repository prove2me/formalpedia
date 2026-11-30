-- Prove2me | Theorems.hex_10.hex_64.Thm_LateralTheory_CohomologicalPurity_Thom_LeafTauNat_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafTauNat_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:54.905458+00:00
-- url     : https://prove2.me/theorems/10645ea1-45a9-5a75-9abb-1a198045696e
-- title:
--   Thom: Leaf Tau Nat of
-- statement:
--   The Thom construction uses the Leaf Tau Nat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauNatPf.lean#L57-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauNatPf.lean#L57-L77

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_b9.hex_9b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauNatPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.LeafTauNat_of (hG : LeafGeo) : LeafTauNat := by sorry
