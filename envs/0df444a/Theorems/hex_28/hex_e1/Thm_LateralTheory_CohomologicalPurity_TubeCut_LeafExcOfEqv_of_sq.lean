-- Prove2me | Theorems.hex_28.hex_e1.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafExcOfEqv_of_sq
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafExcOfEqv_of_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:01:24.875678+00:00
-- url     : https://prove2.me/theorems/28e1b341-8d08-5690-a260-449b1bae56d5
-- title:
--   Tube Cut: Leaf Exc Of Eqv of sq
-- statement:
--   The Tube Cut construction uses the Leaf Exc Of Eqv of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPfSq.lean#L67-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPfSq.lean#L67-L67

import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
import Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafExcOfEqv_of_sq (hS : LeafChiSq) : LeafExcOfEqv := by sorry
