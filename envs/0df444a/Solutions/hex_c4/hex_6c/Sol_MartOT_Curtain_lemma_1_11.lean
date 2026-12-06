-- Prove2me | solution 1 for MartOT.Curtain.lemma_1_11
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:47.941312+00:00
-- url     : https://prove2.me/submissions/c381cd94-f95d-44be-9e56-3bdbfeca3fe8

import Theorems.hex_24.hex_52.Thm_MartOT_HN_lemma_1_11
import Mathlib
import Definitions.hex_e0.hex_ac.Def_MartOT_Var_Setting
namespace MartOT.Curtain

open MeasureTheory

theorem _root_.solution (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : MartOT.Var.ConvexLE μ ν) (c : ℝ → ℝ → ℝ) (hc : Measurable (Function.uncurry c))
    (hint : MartOT.Var.SuffIntegrable μ ν c) (π : Measure (ℝ × ℝ)) (hπ : MartOT.Var.IsOptimal c μ ν π)
    (hfin : MartOT.Var.cost c π < ⊤) :
    ∃ Γ : Set (ℝ × ℝ), MeasurableSet Γ ∧ π Γᶜ = 0 ∧
      ∀ (S : Finset (ℝ × ℝ)) (w : ℝ × ℝ → NNReal), (↑S : Set (ℝ × ℝ)) ⊆ Γ →
        ∀ α' : Measure (ℝ × ℝ),
          MartOT.Var.IsCompetitor (∑ p ∈ S, (w p : ENNReal) • Measure.dirac p) α' →
          MartOT.Var.cost c (∑ p ∈ S, (w p : ENNReal) • Measure.dirac p) ≤ MartOT.Var.cost c α' := by
  exact (_root_.MartOT.HN.lemma_1_11 μ ν hμν c hc hint π hπ hfin)

end MartOT.Curtain

