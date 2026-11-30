-- Prove2me | Theorems.hex_00.hex_02.Thm_IncoherentPurity_Adaptive_rejection_simulation
-- name    : IncoherentPurity.Adaptive.rejection_simulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:00:56.861987+00:00
-- url     : https://prove2.me/theorems/00029e0b-6905-40cc-9ebf-62f244bf364e
-- title:
--   Rejection-sampling simulation of a protocol by Gaussian queries
-- statement:
--   **Classical rejection-sampling simulation of a protocol by Gaussian queries.**
--
--   Suppose a Bernoulli factory $F$ is given which, fed with coins of bias $\Phi(m)$, outputs a coin of bias $(1+m)/2$ for every $m\in[-\tfrac12,\tfrac12]$, with expected cost at most $C_f$. Here $\Phi$ is the standard normal distribution function. Then there is an absolute constant $C>0$ with the following property.
--
--   Fix $d$, an encoding of the traceless Hermitian matrices, a number of copies $n$, and an adaptive incoherent protocol $\mathcal P$. Let $\kappa_0^{(t)}$ be Markov kernels from histories to outcomes; they play the role of the outcome law at the maximally mixed state. Let $c_t(h,y)\in\mathbb R^{d^2-1}$ be measurable query vectors with $|c_t|\le d$. Then there is a query policy $S$, making queries of norm at most $d$, with the following guarantee.
--
--   For every parameter $\theta$ such that:
--
--   1. $\rho_\theta=I/d+\sum_i\theta_iB_i$ is a valid state;
--   2. $|\langle c_t,\theta\rangle|\le\frac12$ everywhere;
--   3. at every step, the joint law of (true history, next outcome) equals the reference joint law tilted by $1+\langle c_t(h,y),\theta\rangle$;
--
--   there is a measure $\alpha$ of total mass at least $0.99$ that is dominated both by the output law of $S$ after $\lceil Cn\rceil$ noisy linear queries and by the true transcript law of $\mathcal P$ on $\rho_\theta$.
--
--   The simulator follows Appendix A of the source:
--
--   - propose an outcome $y\sim\kappa_0$;
--   - accept it with probability $(1+\langle c,\theta\rangle)/2$, by running the factory on the coins $\mathbf 1[\langle c,\theta\rangle+Z\ge0]$ supplied by noisy queries along $c$;
--   - abort once the query budget is exhausted.
--
--   Accepted outcomes have exactly the true conditional law. Each step needs $2$ attempts in expectation, so by Markov's inequality the budget is exhausted with probability at most $0.01$.
-- source:
--   Pinned source (Optimal purity estimation with incoherent measurements), Appendix A, proof of Lemma 6.6, PDF p.24-25

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- Core of Lemma 6.6 (Appendix A, PDF p.24–25): the classical rejection-sampling simulation.
Given a Bernoulli factory turning `Φ(m)`-coins into `(1+m)/2`-coins (`m ∈ [-1/2,1/2]`) with
expected cost `≤ Cf`, a θ-independent reference kernel `κ₀ t` (law of the `t`-th outcome at the
maximally mixed state) and θ-independent query vectors `c t (h,y)` such that the true `t`-th step
is the tilt of `κ₀ t` by `1 + ⟨c t (h,y), θ⟩` (jointly with the true history law), the protocol
is simulated with `⌈C n⌉` noisy linear queries: draw `y ~ κ₀ t h`, accept with probability
`(1+⟨c,θ⟩)/2` using the factory fed with coins `1[response ≥ 0]` of queries `c`, plus one
bookkeeping zero query per attempt; abort when the budget is exhausted (Markov).
Conclusion: the (sub-probability) law `α` of the simulator's output on the non-aborted event is
dominated by both the policy's output law and the true transcript law, and has mass `≥ 0.99`. -/
theorem rejection_simulation (F : CoinFactory) (Cf : ℝ) (hCf : 0 < Cf)
    (hF : ∀ m ∈ Set.Icc (-(1/2 : ℝ)) (1/2), factoryTerminates F (cdf (gaussianReal 0 1) m) ∧
      factoryTrue F (cdf (gaussianReal 0 1) m) = ENNReal.ofReal ((1 + m) / 2) ∧
      factoryCost F (cdf (gaussianReal 0 1) m) ≤ ENNReal.ofReal Cf) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (E : Encoding d) (n : ℕ) (P : Protocol d)
      (κ₀ : ℕ → Kernel (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) P.Outcome)
      (c : ℕ → (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome → Vec (gaussDim d)),
      (∀ t, IsMarkovKernel (κ₀ t)) → (∀ t, Measurable (c t)) →
      (∀ t x, normSq (c t x) ≤ (d : ℝ)^2) →
      ∃ S : QueryPolicy (gaussDim d) (P.Seed × (ℕ → (Unit ⊕ P.Outcome))),
        IsBoundedQuery S (d : ℝ) ∧
        ∀ θ (hρ : ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E θ)),
          (∀ t x, |dot (c t x) θ| ≤ 1/2) →
          (∀ t, (transcriptLaw P ⟨encoded E θ,hρ⟩ t) ⊗ₘ
              (P.step t).comap (fun h => ((⟨encoded E θ,hρ⟩ : State d), h)) measurable_prodMk_left =
            ((transcriptLaw P ⟨encoded E θ,hρ⟩ t) ⊗ₘ κ₀ t).withDensity
              (fun x => ENNReal.ofReal (1 + dot (c t x) θ))) →
          ∃ α : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))),
            α ≤ queryOutputLawAt S ⌈C*(n : ℝ)⌉₊ θ ∧ α ≤ transcriptLaw P ⟨encoded E θ,hρ⟩ n ∧
            ENNReal.ofReal (99/100) ≤ α Set.univ := by sorry

end IncoherentPurity.Adaptive
