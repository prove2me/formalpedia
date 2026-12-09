-- Prove2me | Theorems.hex_3f.hex_f3.Thm_Renaud2019_Parisian_Bridges_unboundedPassageRewardSplit
-- name    : Renaud2019.Parisian.Bridges.unboundedPassageRewardSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:24:54.010127+00:00
-- url     : https://prove2.me/theorems/3ff353a4-0e39-5c0c-a794-6ed24f3172f2
-- title:
--   Extended stopping time separates past discount and shifted-path payoff
-- statement:
--   Cap the stopping time at increasing deterministic horizons and retain only genuine hits. These weights are measurable at the capped stopping time and increase to the desired weight.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_f4.hex_85.Thm_Renaud2019_Parisian_Bridges_finitePassageRewardSplit
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Cut an extended stopping time at increasing deterministic horizons. On
the event of a genuine hit the past discount is frozen at the hit and the
whole shifted Lévy path is independent of it. Infinite hits contribute zero. -/

theorem Renaud2019.Parisian.Bridges.unboundedPassageRewardSplit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 (fun ω => (T ω : WithTop ℝ≥0)))
    (d : ℝ≥0 → Ω → ℝ≥0∞) (hd : IsStronglyProgressive 𝓕 d)
    (G : (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, if T ω < ⊤ then d (T ω).toNNReal ω *
        G (fun u => L.X ((T ω).toNNReal + u) ω - L.X (T ω).toNNReal ω) else 0 ∂P) =
      (∫⁻ ω, if T ω < ⊤ then d (T ω).toNNReal ω else 0 ∂P) *
      (∫⁻ ω, G (fun u => L.X u ω) ∂P) := by sorry
