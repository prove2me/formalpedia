-- Prove2me | Theorems.hex_20.hex_ba.Thm_LateralTheory_CohomologicalPurity_leafIndExc_of
-- name    : LateralTheory.CohomologicalPurity.leafIndExc_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:28:40.123533+00:00
-- url     : https://prove2.me/theorems/20ba842a-9109-5cba-8d0f-7e696565474f
-- title:
--   Cohomological Purity: leaf Ind Exc of
-- statement:
--   The Cohomological Purity construction uses the leaf Ind Exc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafIndExcPf.lean#L61-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafIndExcPf.lean#L61-L107

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_0b.hex_2d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExcPf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.leafIndExc_of (hN : LeafNbhdExc) (hC : LeafHsCont) : LeafIndExc := by sorry
