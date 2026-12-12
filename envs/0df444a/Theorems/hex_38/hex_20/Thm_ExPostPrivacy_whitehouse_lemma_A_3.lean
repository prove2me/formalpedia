-- Prove2me | Theorems.hex_38.hex_20.Thm_ExPostPrivacy_whitehouse_lemma_A_3
-- name    : ExPostPrivacy.whitehouse_lemma_A_3
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:57:48.180264+00:00
-- url     : https://prove2.me/theorems/38204d40-262f-57c3-8178-4cba0e3264d7
-- title:
--   Whitehouse Lemma A.3 — Gaussian mixture crossing
-- statement:
--   Set $b(t)=\sqrt{(t+\gamma)\log((t+\gamma)/(\gamma\beta^2))}$. The chance that $B_t$ ever reaches $b(t)$ is at most $\beta$. For $|B_t|$ the crossing probability equals $\beta$.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Lemma A.3, p. 14, corrected one-sided inequality

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_lemma_A_3 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ) (β : ℝ) (hb : 0 < β) (hb' : β < 1)
    (γ : ℝ) (hg : 0 < γ) :
    μ {w | ∃ t : ℝ≥0, mix t γ β ≤ B t w} ≤ ENNReal.ofReal β ∧
    μ {w | ∃ t : ℝ≥0, mix t γ β ≤ |B t w|} = ENNReal.ofReal β := by sorry

end ExPostPrivacy
