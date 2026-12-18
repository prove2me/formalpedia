-- Prove2me | Theorems.hex_39.hex_ac.Thm_CalibMechDesign_prefixStatisticExpectation
-- name    : CalibMechDesign.prefixStatisticExpectation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:15:18.896095+00:00
-- url     : https://prove2.me/theorems/39ac8c49-42fb-54e0-ad94-df412ab3ca34
-- title:
--   Expectation of a statistic of a prefix and its next record
-- statement:
--   Let $P^T$ be the finite law of play and $K_i$ the conditional law of the record at date $i<T$. For every real function on the state, the first $i$ records, and the following record,
--   $$\mathbb E_{P^T}[g(s,h_i,r_i)]=\mathbb E_{P^i}\left[\sum_r K_i(s,h_i)(r) g(s,h_i,r)\right].$$
--
--   The statistic can record participation, private information or an adjustment based on earlier reports.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.1, finite play laws (C.1)–(C.3), and Appendix D.3.1, finite-horizon play recursion, p. 69.

import Theorems.hex_9d.hex_ec.Thm_CalibMechDesign_playLawPrefix
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

theorem CalibMechDesign.prefixStatisticExpectation {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) (i : Fin T) (g : S → (Fin i.val → Rec Θ M A) → Rec Θ M A → ℝ) :
    (∫ x, g x.1 (fun l => x.2 (l.castLE i.isLt.le)) (x.2 i) ∂playLaw ρ f a0 φ st T) =
      ∫ x, ∑ r, (stepLaw f a0 φ st i.val x {r}).toReal * g x.1 x.2 r ∂playLaw ρ f a0 φ st i.val := by sorry
