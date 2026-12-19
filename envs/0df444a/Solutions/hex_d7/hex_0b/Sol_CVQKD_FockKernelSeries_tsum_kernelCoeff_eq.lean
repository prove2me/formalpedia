-- Prove2me | solution 1 for CVQKD.FockKernelSeries.tsum_kernelCoeff_eq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:29.138337+00:00
-- url     : https://prove2.me/submissions/975499fc-a5de-4271-a37c-a16c029ef586

import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_43.hex_a5.Def_CVQKD_Fock_KernelSeries

section
/-! Evaluation of the actual scalar kernel coefficients.
The mixed evaluation theorem exposes its summability hypothesis; the
two-root theorem proves summability under strict scalar norm bounds.
No physical Fock overlap or invariant-space identification is assumed. -/

namespace CVQKD.FockKernelSeries
open PowerSeries

private theorem hasSum_polynomial_coeff (p : Polynomial ℂ) :
    HasSum (fun k : ℕ => p.coeff k) (p.eval 1) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (s := p.support)
    (fun k hk => (show p.coeff k = 0 by
      simpa only [Polynomial.mem_support_iff, not_not] using hk))
  simpa [Polynomial.eval_eq_sum, Polynomial.sum] using h

private theorem hasSum_coeff_mul {f g : PowerSeries ℂ} {a b : ℂ}
    (hf : HasSum (fun k => coeff k f) a) (hg : HasSum (fun k => coeff k g) b) :
    HasSum (fun k => coeff k (f * g)) (a * b) := by
  have h := hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm
  rw [hf.tsum_eq, hg.tsum_eq] at h
  simpa only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using h

/-- Evaluating the coefficient sum needs only its actual convergence.
The inverse identity is multiplied by a finite polynomial; no spectral-root
or invertibility assumption at the evaluation point is introduced. -/
private theorem kernelCoeff_sum_eq {n : ℕ} {T D S : ℂ}
    (hS : HasSum (kernelCoeff n T D) S) : S = (1 - T + D)⁻¹ ^ n := by
  let p : Polynomial ℂ := 1 - Polynomial.C T * Polynomial.X +
    Polynomial.C D * Polynomial.X ^ 2
  have hp : (p : PowerSeries ℂ) = quadratic T D := by simp [p, quadratic]
  have hq : HasSum (fun k => coeff k (quadratic T D ^ n)) ((1 - T + D) ^ n) := by
    have h := hasSum_polynomial_coeff (p ^ n)
    simpa only [← hp, ← Polynomial.coe_pow, Polynomial.coeff_coe,
      Polynomial.eval_pow, p, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, one_pow, mul_one] using h
  have hprod : quadratic T D ^ n * kernelSeries n T D = 1 := by
    rw [kernelSeries, ← mul_pow, PowerSeries.mul_inv_cancel _ (by simp), one_pow]
  have h := hasSum_coeff_mul hq hS
  rw [hprod] at h
  have h1 : HasSum (fun k => coeff k (1 : PowerSeries ℂ)) 1 := by
    simpa only [← Polynomial.coe_one, Polynomial.coeff_coe, Polynomial.eval_one]
      using hasSum_polynomial_coeff (1 : Polynomial ℂ)
  have heq := h.unique h1
  simpa only [inv_pow] using (inv_eq_of_mul_eq_one_right heq).symm
end CVQKD.FockKernelSeries
end

/-! Evaluation of the actual scalar kernel coefficients.
The mixed evaluation theorem exposes its summability hypothesis; the
two-root theorem proves summability under strict scalar norm bounds.
No physical Fock overlap or invariant-space identification is assumed. -/
open CVQKD
open CVQKD.FockKernelSeries
open PowerSeries

theorem solution {n : ℕ} {T D : ℂ}
    (h : Summable (kernelCoeff n T D)) :
    (∑' k, kernelCoeff n T D k) = (1 - T + D)⁻¹ ^ n :=
  kernelCoeff_sum_eq h.hasSum
