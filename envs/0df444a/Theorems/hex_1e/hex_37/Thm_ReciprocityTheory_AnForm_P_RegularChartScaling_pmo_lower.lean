-- Prove2me | Theorems.hex_1e.hex_37.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_pmo_lower
-- name    : ReciprocityTheory.AnForm.P.RegularChartScaling.pmo_lower
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:46:06.444532+00:00
-- url     : https://prove2.me/theorems/1e37a7ed-8bbc-4aeb-8f0d-920819a8a439
-- title:
--   Regular Chart Scaling: pmo lower
-- statement:
--   The Regular Chart Scaling construction uses the pmo lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartB.lean#L79-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartB.lean#L79-L92

import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}
variable {S : Finset (Fin D)} {u : (Fin D → ℂ) → ℝ} {R C₅ : ℝ}

theorem ReciprocityTheory.AnForm.P.RegularChartScaling.pmo_lower (hR : R ≤ 2) (hC₅ : 0 ≤ C₅) (m : Fin D → ℕ)
    (hb : ∀ z ∈ ball (0 : Fin D → ℂ) R \ coordDiv S, -C₅ * Real.log (rLoc S m z) ≤ u z ∧ u z ≤ C₅)
    {z : Fin D → ℂ} {s : ℝ} (hs : 0 < s) (hsR : closedBall z s ⊆ ball 0 R) :
    -C₅ * Real.log (Real.exp 1 + mTot S m * Real.log (4 / s ^ 2)) ≤ pmoff S u z s := by sorry
