-- Prove2me | Theorems.hex_0b.hex_f3.Thm_Renaud2019_Parisian_Bridges_barrierValuesFromDiagonal
-- name    : Renaud2019.Parisian.Bridges.barrierValuesFromDiagonal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:49:04.664011+00:00
-- url     : https://prove2.me/theorems/0bf34984-46cb-5ff3-a99d-a1405debb41b
-- title:
--   Determine all barrier cash values from the diagonal values and exit transform
-- statement:
--   Before hitting the barrier the cash is zero; the shifted post-hit path carries the diagonal cash multiplied by the stopped passage weight. Above it, add the immediate dividend.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_03.hex_d9.Thm_Renaud2019_Parisian_Bridges_expectedReflectedRecordWeight
import Theorems.hex_86.hex_74.Thm_Renaud2019_Parisian_Bridges_reflectedPrefixExitWeights
import Theorems.hex_63.hex_af.Thm_Renaud2019_Parisian_Bridges_barrierCashInLevels
import Theorems.hex_8b.hex_a4.Thm_Renaud2019_Parisian_Bridges_aboveBarrierCashSplit
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.barrierValuesFromDiagonal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q x b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (hP : IsParisianPolicy L x (barrierStrategy L x b))
    (hPb : IsParisianPolicy L b (barrierStrategy L b b))
    (Z : ℝ → ℝ) (hZ : ∀ x, 0 < Z x) (g : ℝ) (hg : 0 < g)
    (hE : ∀ x a : ℝ, x ≤ a → 0 ≤ a →
      killedUpValue L p q x a = ENNReal.ofReal (Z x/Z a))
    (hDiag : occupationPolicyValue L p q b (barrierStrategy L b b) = ENNReal.ofReal (Z b/g)) :
    occupationPolicyValue L p q x (barrierStrategy L x b) = ENNReal.ofReal
      (if x ≤ b then Z x/g else x-b+Z b/g) := by sorry
