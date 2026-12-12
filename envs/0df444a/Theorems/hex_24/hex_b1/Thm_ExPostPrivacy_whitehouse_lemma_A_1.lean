-- Prove2me | Theorems.hex_24.hex_b1.Thm_ExPostPrivacy_whitehouse_lemma_A_1
-- name    : ExPostPrivacy.whitehouse_lemma_A_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:57:25.767823+00:00
-- url     : https://prove2.me/theorems/24b190a3-a8d8-5c46-8635-f104471c3ff0
-- title:
--   Whitehouse Lemma A.1 — Ville’s inequality
-- statement:
--   For a nonnegative right-continuous supermartingale with positive initial mean $m$, the probability of reaching $m/\beta$ at any time is at most $\beta$ for $0<\beta<1$.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Lemma A.1, p. 14, positive mean and right-continuity conventions

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_lemma_A_1 {Ω ι : Type} [m : MeasurableSpace Ω]
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ι m) (X : ι → Ω → ℝ) (hs : Supermartingale X F μ)
    (hn : ∀ t, ∀ᵐ w ∂μ, 0 ≤ X t w)
    (hr : ∀ᵐ w ∂μ, ∀ t, ContinuousWithinAt (fun u => X u w) (Set.Ici t) t)
    (hp : 0 < ∫ w, X ⊥ w ∂μ) (β : ℝ) (hb : 0 < β) (hb' : β < 1) :
    μ {w | ∃ t, (∫ v, X ⊥ v ∂μ) / β ≤ X t w} ≤ ENNReal.ofReal β := by sorry

end ExPostPrivacy
