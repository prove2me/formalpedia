-- Prove2me | Theorems.hex_05.hex_de.Thm_Renaud2019_Parisian_Bridges_maskedFiniteCashIntegrable
-- name    : Renaud2019.Parisian.Bridges.maskedFiniteCashIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:53:48.669194+00:00
-- url     : https://prove2.me/theorems/05deb9b1-9bdb-5630-aed6-04c036a06b59
-- title:
--   The actual masked finite-horizon cash is integrable
-- statement:
--   Dominate it by the funded cumulative payment and use the exact measurable Stieltjes kernel.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_52.hex_e8.Thm_Renaud2019_Parisian_Bridges_dividendFixedHorizonMeasure
import Theorems.hex_76.hex_6b.Thm_AvramDividend_Classical_dividendMeasure_global_sfinite_kernel_exists
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.maskedFiniteCashIntegrable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (T : ℝ) (hT : 0 ≤ T) (hDi : Integrable (D (T+1).toNNReal) P)
    (B : ℝ → Ω → ℝ) (hBm : Measurable (Function.uncurry B))
    (hB : ∀ t ω, 0 ≤ B t ω ∧ B t ω ≤ 1) (A : Set (ℝ × Ω)) (hA : MeasurableSet A) :
    let V (ω : Ω) := ∫ t in {t : ℝ | (t,ω) ∈ A}, B t ω
      ∂(dividendMeasure D ω).restrict (Icc 0 T)
    let W (ω : Ω) := ∫⁻ t in {t : ℝ | (t,ω) ∈ A}, ENNReal.ofReal (B t ω)
      ∂(dividendMeasure D ω).restrict (Icc 0 T)
    (∀ ω, 0 ≤ V ω ∧ V ω ≤ D (T+1).toNNReal ω) ∧ Integrable V P ∧ Measurable W ∧
      (∫⁻ ω,W ω ∂P) = ENNReal.ofReal (∫ ω,V ω ∂P) := by sorry
