-- Prove2me | Theorems.hex_44.hex_15.Thm_LateralTheory_CohomologicalPurity_Bd_LeafGood_of
-- name    : LateralTheory.CohomologicalPurity.Bd.LeafGood_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:32:15.205768+00:00
-- url     : https://prove2.me/theorems/441501d2-3eee-5574-98df-3b12c16fb8b6
-- title:
--   Bd: Leaf Good of
-- statement:
--   The Bd construction uses the Leaf Good of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGoodPf.lean#L12-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGoodPf.lean#L12-L35

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_f0.hex_ea.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGoodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd

theorem LateralTheory.CohomologicalPurity.Bd.LeafGood_of : LeafGood := by sorry
