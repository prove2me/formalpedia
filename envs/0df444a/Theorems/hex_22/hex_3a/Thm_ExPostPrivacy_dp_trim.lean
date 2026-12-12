-- Prove2me | Theorems.hex_22.hex_3a.Thm_ExPostPrivacy_dp_trim
-- name    : ExPostPrivacy.dp_trim
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:34:04.321506+00:00
-- url     : https://prove2.me/theorems/223a888f-f03f-5948-a3b4-2f5feaa812dc
-- title:
--   Pure privacy on weighted good components
-- statement:
--   Let $P,Q$ be probability measures satisfying both ordered event inequalities of approximate differential privacy with $ε≥0$ and $0≤δ≤1$. Then $P,Q$ respectively dominate $(1-δ)U,(1-δ)V$ for probability laws $U,V$ that dominate one another up to the multiplicative factor $e^ε$.
-- source:
--   Supporting result for Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 2.3. This is an auxiliary statement in the textbook formalization.

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory ZCDPtoGDP.Sharp
open scoped ProbabilityTheory ENNReal NNReal

namespace ExPostPrivacy

theorem dp_trim {Y : Type} [MeasurableSpace Y] (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ε δ : ℝ) (he : 0 ≤ ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hpq : ∀ S, MeasurableSet S → P S ≤ ENNReal.ofReal (Real.exp ε) * Q S + ENNReal.ofReal δ)
    (hqp : ∀ S, MeasurableSet S → Q S ≤ ENNReal.ofReal (Real.exp ε) * P S + ENNReal.ofReal δ) :
    ∃ U V : Measure Y, IsProbabilityMeasure U ∧ IsProbabilityMeasure V ∧
      ENNReal.ofReal (1-δ) • U ≤ P ∧ ENNReal.ofReal (1-δ) • V ≤ Q ∧
      U ≤ ENNReal.ofReal (Real.exp ε) • V ∧ V ≤ ENNReal.ofReal (Real.exp ε) • U := by sorry

end ExPostPrivacy
