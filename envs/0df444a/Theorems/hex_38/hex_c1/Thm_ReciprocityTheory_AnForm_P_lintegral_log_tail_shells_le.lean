-- Prove2me | Theorems.hex_38.hex_c1.Thm_ReciprocityTheory_AnForm_P_lintegral_log_tail_shells_le
-- name    : ReciprocityTheory.AnForm.P.lintegral_log_tail_shells_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:35.224024+00:00
-- url     : https://prove2.me/theorems/38c14fc9-34ea-59a3-b1a5-2e6c3e59f6f4
-- title:
--   P: lintegral log tail shells le
-- statement:
--   The P construction uses the lintegral log tail shells le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBound.lean#L29-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBound.lean#L29-L131

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_88.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundB
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section

theorem ReciprocityTheory.AnForm.P.lintegral_log_tail_shells_le {X : Type} [MeasurableSpace X] (μ : Measure X) (ρ : X → ℝ) (K : ℝ)
    (hρ : Measurable ρ) (hK : 0 ≤ K)
    (h : ∀ R : ℝ, Real.exp 1 ≤ R → μ {y | R ≤ ρ y} ≤ ENNReal.ofReal (K * Real.log R / R))
    (R : ℝ) (hR : Real.exp 1 ≤ R) :
    ∫⁻ y in {y | R ≤ ρ y}, ENNReal.ofReal (Real.log (ρ y)) ∂μ ≤
      ENNReal.ofReal (16 * K * Real.log R ^ 2 / R) := by sorry
