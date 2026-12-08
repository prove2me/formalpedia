-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_eq_pairwise_rate_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:35:28.568947+00:00
-- url     : https://prove2.me/submissions/5b7fe496-9dcf-4abf-a891-281af4acfb27

import Theorems.hex_bd.hex_a1.Thm_BOLDSelect_Balance_root_bernoulli
import Theorems.hex_71.hex_04.Thm_BOLDSelect_Balance_bernoulli_pairwise_rate_unique_minimizer

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1) (xstar w : Fin M) (hw : p w < p xstar)
    (N : Fin M → ℕ) (h1 : 0 < N xstar) (h2 : 0 < N w) :
    gammaRate Fam N p xstar w =
      ⨅ v ∈ Icc (p w) (p xstar), (N xstar : ℝ≥0∞) * rateE Fam xstar v (p xstar) +
        (N w : ℝ≥0∞) * rateE Fam w v (p w) := by
  have hγ : ∀ x, (0 : ℝ) < max (N x : ℝ) 1 := fun x => lt_max_of_lt_right one_pos
  have e1 : max (N xstar : ℝ) 1 = N xstar := max_eq_left (by exact_mod_cast h1)
  have e2 : max (N w : ℝ) 1 = N w := max_eq_left (by exact_mod_cast h2)
  have h := bernoulli_pairwise_rate_unique_minimizer Fam hFam p hp xstar w hw
    (fun x => max (N x : ℝ) 1) hγ
  dsimp only at h
  rw [e1, e2, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at h
  have hr := root_bernoulli Fam hFam N p xstar w h1 h2 (hp xstar) (hp w)
  have hl : ∀ x, Real.log (p x / (1 - p x)) = Real.log (p x) - Real.log (1 - p x) := fun x =>
    Real.log_div (hp x).1.ne' (by linarith [(hp x).2])
  rw [hl, hl] at h
  unfold gammaRate
  rw [hr, one_div]
  exact h.2.1


