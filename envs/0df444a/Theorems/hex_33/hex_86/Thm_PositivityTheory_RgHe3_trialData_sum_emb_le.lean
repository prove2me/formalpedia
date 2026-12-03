-- Prove2me | Theorems.hex_33.hex_86.Thm_PositivityTheory_RgHe3_trialData_sum_emb_le
-- name    : PositivityTheory.RgHe3.trialData.sum_emb_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T22:21:58.336189+00:00
-- url     : https://prove2.me/theorems/33868e06-3387-5c22-95bf-d248a3610a7d
-- title:
--   trial Data: sum emb le
-- statement:
--   The trial Data construction uses the sum emb le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/NormDifferenceBounds/TrialOfInputs.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/NormDifferenceBounds/TrialOfInputs.lean#L15-L24

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_c5.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_NormDifferenceBounds_TrialOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.trialData

theorem PositivityTheory.RgHe3.trialData.sum_emb_le {m k : ℕ} (ι : Fin m → Fin k) (hι : Function.Injective ι) (f : Fin k → Fin k → ℝ)
    (hf : ∀ a b, 0 ≤ f a b) : ∑ a, ∑ b, f (ι a) (ι b) ≤ ∑ a, ∑ b, f a b := by sorry
