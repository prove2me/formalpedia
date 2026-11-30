-- Prove2me | Theorems.hex_06.hex_15.Thm_LateralTheory_CohomologicalPurity_LeafPurRed_of
-- name    : LateralTheory.CohomologicalPurity.LeafPurRed_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:21.49482+00:00
-- url     : https://prove2.me/theorems/06154ec9-c488-595d-a50d-fa60e7169bdd
-- title:
--   Cohomological Purity: Leaf Pur Red of
-- statement:
--   The Cohomological Purity construction uses the Leaf Pur Red of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurRedPf.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurRedPf.lean#L80-L86

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_bf.hex_ff.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurRedPf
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
open LateralTheory LateralTheory.CohomologicalPurity
open PurPf PurRedPf

theorem LateralTheory.CohomologicalPurity.LeafPurRed_of : EtalePurityReduction := by sorry
