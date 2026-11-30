-- Prove2me | Theorems.hex_26.hex_92.Thm_LateralTheory_CohomologicalPurity_ChartCut_pick_span_top
-- name    : LateralTheory.CohomologicalPurity.ChartCut.pick_span_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:26.670276+00:00
-- url     : https://prove2.me/theorems/2692383b-37b8-54ef-a125-e119b5468a4e
-- title:
--   Chart Cut: pick span top
-- statement:
--   The Chart Cut construction uses the pick span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPickPf.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPickPf.lean#L8-L17

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_14.hex_83.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPickPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ChartCut

theorem LateralTheory.CohomologicalPurity.ChartCut.pick_span_top (A M K : Type) [CommRing A] [AddCommGroup M] [Module A M] [Field K] [Algebra A K] :
    Submodule.span K (Set.range fun m : M => (1 : K) ⊗ₜ[A] m) = ⊤ := by sorry
