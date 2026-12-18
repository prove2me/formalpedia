-- Prove2me | Theorems.hex_33.hex_ad.Thm_UnstructuredDemand_case2_score_expansion
-- name    : UnstructuredDemand.case2_score_expansion
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:33:15.744569+00:00
-- url     : https://prove2.me/theorems/33ad6a89-dcf8-5dc4-af43-72e3a9a25d97
-- title:
--   Lemma 2 — individual score expansion and ordinary Gaussian leading term
-- statement:
--   Under the Case 2 standing conditions, Assumption 3 and gammaHat=gamma0+o_p(1), there exist vector and matrix o_p(1) remainders such that sqrt(n)S_hat = Z_n + o_p(1) - (H+o_p(1))sqrt(n)(gammaHat-gamma0), with Z_n exactly the expression in Lemma 2 (S_hat sums over the outside option and all inside choices, Z_n uses the inside-choice covariance). Z_n converges in distribution to N(0,H).
--
--   Differences from the source:
--   - encoding: (d_i, p_i, y_i) are independent across individuals; k_i and sigma_i are random functions of (p_i, y_i); sigma_0=1-sum_j sigma_j and d_i0=1-sum_j d_ij → observations (obsState_i, choice_i) are i.i.d. and measurable; k_i and sigma_i are fixed measurable functionals of obsState_i; choices and probabilities are vectors over Fin (J+1) with the outside option as the last coordinate, choices one-hot and probabilities summing to one on Gamma; (23) is the conditional-mean identity given obsState_i; reason: explicit rendering of the Section 6.2 / Section 3 standing setting (pp. 18-21, 38)
--   - reading: Assumption 3(ii) bounds V_i(.)^(-1) on N without stating positivity separately → choice probabilities (outside option included) are strictly positive on N almost surely; reason: V_i = diag(sigma_i) - sigma_i sigma_i is invertible exactly when all inside and outside probabilities are positive, so Assumption 3(ii) presupposes this on N
--   - encoding: vector and matrix terms are written o_p(1) → existential vector and coordinatewise-matrix remainder sequences converge to zero in probability; reason: this is the quantified finite-dimensional meaning of the printed notation
--   - encoding: ->d N(0, V) → stable convergence relative to the trivial sigma-algebra {empty, Omega} (scalar CDFs at continuity points; Cramer-Wold projections for vectors), with the limit specified by its characteristic function; reason: the paper defines convergence in distribution as this special case of its stable-convergence definition (p. 35)
--   - encoding: the source writes asymptotic sequences and their limit random variables → the sequence and limit live on one probability space; probabilities of events defined by the sequence are outer probabilities, so no measurability of the estimator is presupposed; reason: for measurable random variables this is literally the printed event probability
-- source:
--   arXiv:2601.05374v2, Lemma 2, p. 52 (PDF 53)

import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2

set_option autoImplicit false

open MeasureTheory

namespace UnstructuredDemand

/-- Lemma 2, arXiv:2601.05374v2, p. 52 (PDF 53): the individual score expansion
has the printed minus sign and an ordinary centered Gaussian leading term. -/
theorem case2_score_expansion
    {Ω : Type*} [MeasurableSpace Ω] (dγ J dθ de dObs : ℕ)
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (fun _ ↦ 1)) :
    ∃ (r : ℕ → Ω → Vec dγ) (R : ℕ → Ω → Mat dγ dγ) (Z : Ω → Vec dγ),
      StochLittleO μ r (fun _ ↦ 1) ∧ StochLittleOMatrix μ R (fun _ ↦ 1) ∧
      (∀ (n : ℕ) w,
        (Real.sqrt n) • case2Score E n w = case2LeadingScore E n w + r n w -
          Matrix.mulVec (case2H E μ + R n w)
            ((Real.sqrt n) • (E.γHat n w - E.γ0))) ∧
      VectorInDistribution μ (case2LeadingScore E) Z ∧
      IsCenteredGaussianVector μ Z (case2H E μ) := by sorry

end UnstructuredDemand
