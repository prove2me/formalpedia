-- Prove2me | Theorems.hex_21.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivF_loc_int
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivF.loc_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:03:19.076172+00:00
-- url     : https://prove2.me/theorems/213ebc5e-1b9e-52a2-95b4-3055164e4bf7
-- title:
--   Up Div F: loc int
-- statement:
--   The Up Div F construction uses the loc int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/UpDivStatementPfF.lean#L256-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/UpDivStatementPfF.lean#L256-L299

import Definitions.hex_a1.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfC
import Definitions.hex_04.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfF
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivF
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Set Filter
open scoped ENNReal
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivF.loc_int {U U' : Set (V n)} (hU : IsOpen U) (hU'o : IsOpen U') {g : V n → ℂ}
    (hU' : ∀ y, y ∈ U' ↔ y ∈ U ∧ g y ≠ 0) {H : V n → ℂ} (hH : ContinuousOn H U')
    {ω : V n → ℝ} (hω : ∀ K ⊆ U, IsCompact K → ∃ c > 0, ∀ y ∈ K ∩ U', c ≤ ω y)
    (hI : ∫⁻ y in U', ENNReal.ofReal (‖H y‖ ^ 2 * ω y) < ⊤) :
    ∀ z ∈ U, ∃ r > 0, ball z r ⊆ U ∧ IntegrableOn (fun y => ‖H y‖ ^ 2) (ball z r \ {y | g y = 0}) := by sorry
