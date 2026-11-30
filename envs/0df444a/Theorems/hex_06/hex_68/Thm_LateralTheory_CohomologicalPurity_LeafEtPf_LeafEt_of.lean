-- Prove2me | Theorems.hex_06.hex_68.Thm_LateralTheory_CohomologicalPurity_LeafEtPf_LeafEt_of
-- name    : LateralTheory.CohomologicalPurity.LeafEtPf.LeafEt_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:33.07045+00:00
-- url     : https://prove2.me/theorems/0668fe86-c443-5fac-9a5c-c931cfe91220
-- title:
--   Leaf Et Pf: Leaf Et of
-- statement:
--   The Leaf Et Pf construction uses the Leaf Et of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEtPf.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEtPf.lean#L62-L64

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_62.hex_1c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct KaehlerDifferential
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafEtPf

theorem LateralTheory.CohomologicalPurity.LeafEtPf.LeafEt_of : ChartCut.LeafEt := by sorry
