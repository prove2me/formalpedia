-- Prove2me | Theorems.hex_40.hex_de.Thm_NSChernoff_appendix_step3_upper
-- name    : NSChernoff.appendix_step3_upper
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:28.751832+00:00
-- url     : https://prove2.me/theorems/40de5cfe-0318-54b4-b39b-1030161587b4
-- title:
--   Appendix step 3 — upper risk bound: Err(λ*_n) ≤ A(s)^n for s ∈ (0,1), hence (1/n) log Err(λ*_n) ≤ inf_s H(s)
-- statement:
--   Let $P_0,P_1$ be probability measures on an arbitrary measurable space, $\mu=P_0+P_1$, $p_i=dP_i/d\mu$, $A(s)=\int p_1^sp_0^{1-s}d\mu$, $H=\log A$, and let $\lambda^*_n$ be the maximum-likelihood test on $\Omega^n$. With the Appendix's error $\mathrm{Err}(\lambda^*_n)=E^n_0\lambda^*_n+E^n_1(1-\lambda^*_n)$ of (21), for every $n\ge1$:
--
--   (a) $\mathrm{Err}(\lambda^*_n)\le\exp(nH(s))=A(s)^n$ for every $s\in(0,1)$;
--
--   (b) $\frac1n\log\mathrm{Err}(\lambda^*_n)\le\inf_{0\le s\le1}H(s)$.
--
--   Differences from the source:
--   - reading: Err(λ*_n) in the Appendix → testErrSum = E_{P0^n} λ*_n + E_{P1^n}(1 − λ*_n), without the ½ of (2); reason: the Appendix defines Err(λ*_n) by identity (21), p. 13, without the factor ½; the halved bound follows a fortiori
--   - encoding: for all n ∈ N → for all n ≥ 1; reason: the paper's N starts at 1; at n = 0 Lean's 1/0 = 0 would turn (b) into 0 ≤ inf H, which is not the paper's claim
--   - encoding: exp(n H(s)) → A(s)^n in [0,∞]; reason: exp(n log A(s)) = A(s)^n, including A(s) = 0; same values
--   - encoding: p_i = dP_i/dμ, μ = P0 + P1, A(s) = ∫ p1^s p0^{1−s} dμ → p_i = P_i.rnDeriv (P0 + P1) (ENNReal-valued), A(s) = ∫⁻ p1^s · p0^{1−s} d(P0 + P1) with ENNReal powers (0^0 = 1); reason: the Radon–Nikodym derivative is the paper's density; 0^0 = 1 gives A(0) = A(1) = 1 exactly as on p. 11; same values
--   - encoding: product measure P^n of n i.i.d. observations on Ω^n → Measure.pi (fun _ : Fin n => P) on Fin n → Ω; reason: Lean's product measure; same instances
--   - encoding: log of an error probability that may vanish; liminf / lim / inf of such logs → EReal-valued logarithm (ENNReal.log, log 0 = −∞), (1/n)·log computed in EReal, liminf/limit/infimum in EReal; reason: the errors vanish when the hypotheses are orthogonal or mutually singular, and the source's bound is then log 0 = −∞; EReal keeps those cases with their intended values; same instances
-- source:
--   arXiv:quant-ph/0607216v2, Upper risk bound (Appendix, proof step 3, p. 13)

import Mathlib
import Definitions.hex_47.hex_f1.Def_NSChernoff_Classical

open MeasureTheory
open scoped ENNReal

/-!
Upper risk bound, Appendix, proof of Theorem 2.1, step 3, p. 13, of M. Nussbaum and A. Szkoła,
arXiv:quant-ph/0607216v2. The Appendix's `Err(λ*_n)` is the unhalved sum (21)
`E^n_0 λ*_n + E^n_1 (1 − λ*_n)` (`testErrSum`), and `H(s) = log A(s)`.
-/

namespace NSChernoff

/-- Appendix step 3: for probability measures `P0, P1` on an arbitrary measurable space and every
`n ≥ 1`, the maximum-likelihood test `λ*_n` satisfies
(a) `Err(λ*_n) ≤ exp(n H(s)) = A(s)^n` for every `s ∈ (0, 1)`, and
(b) `(1/n) log Err(λ*_n) ≤ inf_{0 ≤ s ≤ 1} H(s)`,
with `Err(λ*_n) = E_{P0^n} λ*_n + E_{P1^n} (1 − λ*_n)` as in (21). -/
theorem appendix_step3_upper {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (n : ℕ) (hn : 1 ≤ n) :
    (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        testErrSum (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) ≤
          affinity P0 P1 s ^ n) ∧
      normLog n (testErrSum (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n)) ≤
        chernoffExponent P0 P1 := by sorry

end NSChernoff
