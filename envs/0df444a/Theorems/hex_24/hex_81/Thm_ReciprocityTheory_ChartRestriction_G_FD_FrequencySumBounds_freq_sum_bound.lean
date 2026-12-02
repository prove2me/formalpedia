-- Prove2me | Theorems.hex_24.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrequencySumBounds_freq_sum_bound
-- name    : ReciprocityTheory.ChartRestriction.G.FD.FrequencySumBounds.freq_sum_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:35:50.249164+00:00
-- url     : https://prove2.me/theorems/2481841b-afcb-5740-b937-6494dfd8c50e
-- title:
--   Frequency Sum Bounds: freq sum bound
-- statement:
--   The Frequency Sum Bounds construction uses the freq sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FrequencySumBounds.lean#L15-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FrequencySumBounds.lean#L15-L160

import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Definitions.hex_f5.hex_76.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FrequencySumBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.FD.FrequencySumBounds
open NumberField Complex Module
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.FD.FrequencySumBounds.freq_sum_bound (X : Data E r) (la : Wt X.Ψ r) (a : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, ∀ F : Finset (X.Ψ → ℝ), (∀ ν ∈ F, IsFreq X la ν) →
      ∑ ν ∈ F, Real.exp (-a * ∑ τ, ν τ) ≤ K := by sorry
