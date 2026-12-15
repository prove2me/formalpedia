-- Prove2me | Theorems.hex_06.hex_67.Thm_NSChernoff_appendix_step5_lower
-- name    : NSChernoff.appendix_step5_lower
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:24.381258+00:00
-- url     : https://prove2.me/theorems/06672882-4a78-5dd9-ac46-8ae0ed707c20
-- title:
--   Appendix step 5 — lower risk bound: liminf n⁻¹ log Err(λ_n) ≥ liminf n⁻¹ log Err(λ*_n) ≥ inf_s H(s)
-- statement:
--   Let $P_0,P_1$ be probability measures on an arbitrary measurable space, $\mu=P_0+P_1$, $p_i=dP_i/d\mu$, $H(s)=\log\int p_1^sp_0^{1-s}d\mu$, and $\lambda^*_n$ the maximum-likelihood test on $\Omega^n$. For any sequence of test functions $\lambda_n$ on $\Omega^n$, $n\in\mathbb N$,
--
--   (a) $\liminf_{n\to\infty}n^{-1}\log\mathrm{Err}(\lambda_n)\ge\liminf_{n\to\infty}n^{-1}\log\mathrm{Err}(\lambda^*_n)$;
--
--   (b) $\liminf_{n\to\infty}n^{-1}\log\mathrm{Err}(\lambda^*_n)\ge\inf_{0\le s\le1}H(s)$,
--
--   where $\mathrm{Err}(\lambda)=\tfrac12(E_{P_0^n}\lambda+E_{P_1^n}(1-\lambda))$.
--
--   Differences from the source:
--   - encoding: Err(λ_n) of the Appendix, unhalved by (21) → testErr with the factor ½ of (2); reason: the factor ½ changes n⁻¹ log Err by −(log 2)/n → 0, so both liminfs are the same; the planned reading uses (2)
--   - encoding: Err(λ) = ½(E_{P0} λ + E_{P1}(1 − λ)) and Δ = inf over test functions 0 ≤ λ ≤ 1 → testErr with lower Lebesgue integrals of ENNReal.ofReal of the integrand, bayesErr = ⨅ over measurable φ : Ω → ℝ with 0 ≤ φ ≤ 1, valued in [0, ∞]; reason: test functions are measurable [0,1]-valued (p. 1); the lintegral of a [0,1]-valued function is its expectation; same values
--   - encoding: p_i = dP_i/dμ, μ = P0 + P1, A(s) = ∫ p1^s p0^{1−s} dμ → p_i = P_i.rnDeriv (P0 + P1) (ENNReal-valued), A(s) = ∫⁻ p1^s · p0^{1−s} d(P0 + P1) with ENNReal powers (0^0 = 1); reason: the Radon–Nikodym derivative is the paper's density; 0^0 = 1 gives A(0) = A(1) = 1 exactly as on p. 11; same values
--   - encoding: product measure P^n of n i.i.d. observations on Ω^n → Measure.pi (fun _ : Fin n => P) on Fin n → Ω; reason: Lean's product measure; same instances
--   - encoding: log of an error probability that may vanish; liminf / lim / inf of such logs → EReal-valued logarithm (ENNReal.log, log 0 = −∞), (1/n)·log computed in EReal, liminf/limit/infimum in EReal; reason: the errors vanish when the hypotheses are orthogonal or mutually singular, and the source's bound is then log 0 = −∞; EReal keeps those cases with their intended values; same instances
-- source:
--   arXiv:quant-ph/0607216v2, Lower risk bound (Appendix, proof step 5, p. 17)

import Mathlib
import Definitions.hex_47.hex_f1.Def_NSChernoff_Classical

open MeasureTheory Filter
open scoped ENNReal

/-!
Lower risk bound, Appendix, proof of Theorem 2.1, step 5, p. 17, of M. Nussbaum and A. Szkoła,
arXiv:quant-ph/0607216v2: for any sequence of test functions `λ_n` on `Ω^n`,
`liminf n⁻¹ log Err(λ_n) ≥ liminf n⁻¹ log Err(λ*_n) ≥ inf_{0 ≤ s ≤ 1} H(s)`.
Here `Err` is the error (2) with weights `½` (`testErr`).
-/

namespace NSChernoff

/-- Appendix step 5: for probability measures `P0, P1` on an arbitrary measurable space and every
sequence of test functions `φ n` on `Ω^n`,
(a) `liminf_n (1/n) log Err(φ n) ≥ liminf_n (1/n) log Err(λ*_n)` and
(b) `liminf_n (1/n) log Err(λ*_n) ≥ inf_{0 ≤ s ≤ 1} log A(s)`. -/
theorem appendix_step5_lower {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (φ : ∀ n : ℕ, (Fin n → Ω) → ℝ) (hφ : ∀ n, IsTestFn (φ n)) :
    liminf (fun n : ℕ => normLog n (testErr (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n)))
        atTop ≤
      liminf (fun n : ℕ => normLog n (testErr (prodMeasure P0 n) (prodMeasure P1 n) (φ n))) atTop ∧
    chernoffExponent P0 P1 ≤
      liminf (fun n : ℕ => normLog n (testErr (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n)))
        atTop := by sorry

end NSChernoff
