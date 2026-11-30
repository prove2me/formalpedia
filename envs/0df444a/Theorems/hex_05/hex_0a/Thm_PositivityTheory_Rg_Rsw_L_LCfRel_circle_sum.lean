-- Prove2me | Theorems.hex_05.hex_0a.Thm_PositivityTheory_Rg_Rsw_L_LCfRel_circle_sum
-- name    : PositivityTheory.Rg.Rsw.L.LCfRel.circle_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:09.926998+00:00
-- url     : https://prove2.me/theorems/050a05a5-7c93-589c-97ac-1415899363ce
-- title:
--   LCf Rel: circle sum
-- statement:
--   The LCf Rel construction uses the circle sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelA.lean#L116-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelA.lean#L116-L127

import Mathlib
import Definitions.hex_2f.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCfRelA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric Complex
open scoped Topology NNReal ENNReal Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCfRel

theorem PositivityTheory.Rg.Rsw.L.LCfRel.circle_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (g : ι → ℂ → ℂ) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ i ∈ s, ContinuousOn (g i) (sphere c R)) :
    (∮ z in C(c, R), ∑ i ∈ s, a i * g i z) = ∑ i ∈ s, a i * ∮ z in C(c, R), g i z := by sorry
