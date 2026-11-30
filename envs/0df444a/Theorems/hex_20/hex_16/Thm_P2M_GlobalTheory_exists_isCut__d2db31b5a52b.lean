-- Prove2me | Theorems.hex_20.hex_16.Thm_P2M_GlobalTheory_exists_isCut__d2db31b5a52b
-- name    : P2M_GlobalTheory_exists_isCut__d2db31b5a52b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:38.023588+00:00
-- url     : https://prove2.me/theorems/2016f0d4-a8fb-54ee-868e-4917a014180f
-- title:
--   P2 M Global Theory exists is Cut  d2db31b5a52b: P2 M Global Theory exists is Cut  d2db31b5a52b
-- statement:
--   The P2 M Global Theory exists is Cut  d2db31b5a52b construction uses the P2 M Global Theory exists is Cut  d2db31b5a52b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothCutoffSlopeThreeQuarters.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothCutoffSlopeThreeQuarters.lean#L41-L41

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_2d.hex_29.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_Cutoff
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_3c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothCutoffSlopeThreeQuarters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory

theorem P2M_GlobalTheory_exists_isCut__d2db31b5a52b : ∀ T : ℝ, ∃ θ : ℝ → ℝ, IsCut T θ := by sorry

alias «GlobalTheory».«exists_isCut₂» := P2M_GlobalTheory_exists_isCut__d2db31b5a52b
