-- Prove2me | Theorems.hex_43.hex_e0.Thm_MainStatements_WeightKernel_PClosedGraph_norm_tsum_mul_le
-- name    : MainStatements.WeightKernel.PClosedGraph.norm_tsum_mul_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:18:43.680211+00:00
-- url     : https://prove2.me/theorems/43e0c95e-7315-5a53-bd7e-3ac03784b440
-- title:
--   PClosed Graph: norm tsum mul le
-- statement:
--   The PClosed Graph construction uses the norm tsum mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PClosedGraph.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PClosedGraph.lean#L26-L35

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Mathlib
import Definitions.hex_56.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PClosedGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PClosedGraph
variable {Ω I : Type} [MeasurableSpace Ω] {m : Measure Ω} {u : I → Ω → ℂ}

theorem MainStatements.WeightKernel.PClosedGraph.norm_tsum_mul_le {x : Ω} {M : ℝ} (hM : ∀ i, ‖u i x‖ ≤ M) (a : lp (fun _ : I => ℂ) 1) :
    ‖∑' i, a i * u i x‖ ≤ ‖a‖ * M := by sorry
