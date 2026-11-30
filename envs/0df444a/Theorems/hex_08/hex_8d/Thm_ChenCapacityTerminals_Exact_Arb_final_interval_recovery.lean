-- Prove2me | Theorems.hex_08.hex_8d.Thm_ChenCapacityTerminals_Exact_Arb_final_interval_recovery
-- name    : ChenCapacityTerminals.Exact.Arb.final_interval_recovery
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:21:09.819436+00:00
-- url     : https://prove2.me/theorems/088d8609-cdfd-59cc-87de-b6abe3267d71
-- title:
--   Corollary 5.1: the final bisection interval contains a unique fraction with denominator $\le n-1$, found by scanning denominators
-- statement:
--   This is the recovery step in the proof of Corollary 5.1: "For positive total weight, bisect $[0,c(E)]$ to width less than $n^{-3}$. The optimum has denominator at most $n-1$, so a unique rational with denominator at most $n-1$ lies in the final interval. It can be recovered by examining all $n-1$ denominators."
--
--   Let $n\ge2$ and let $[\ell,h)$ be an interval of width
--   $$h-\ell<\frac1{n^3}$$
--   that contains $\Gamma=a/b$, where $1\le b\le n-1$ (the fractional arboricity $\Gamma_f$ has this form). Then:
--   1. **Uniqueness.** Every fraction $c/d\in[\ell,h)$ with $1\le d\le n-1$ equals $\Gamma$.
--   2. **Scan.** For each denominator $1\le d\le n-1$, the smallest fraction with denominator $d$ that is at least $\ell$ is $\lceil \ell d\rceil/d$. If it is below $h$, it equals $\Gamma$.
--   3. **Termination.** At the denominator $d=b$ the candidate $\lceil \ell b\rceil/b$ lies below $h$, so the scan always finds $\Gamma$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1: 'bisect [0, c(E)] to width less than n^-3 ... a unique rational with denominator at most n - 1 lies in the final interval. It can be recovered by examining all n - 1 denominators'.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Arb

theorem final_interval_recovery (n : ℕ) (hn : 2 ≤ n) (lo hi : ℝ) (hw : hi - lo < 1 / (n : ℝ) ^ 3)
    (a : ℤ) (b : ℕ) (hb : 1 ≤ b) (hbn : b ≤ n - 1)
    (hlo : lo ≤ (a : ℝ) / b) (hhi : (a : ℝ) / b < hi) :
    -- uniqueness: no other fraction with denominator at most n - 1 lies in [lo, hi)
    (∀ (c : ℤ) (d : ℕ), 1 ≤ d → d ≤ n - 1 → lo ≤ (c : ℝ) / d → (c : ℝ) / d < hi →
      (c : ℝ) / d = (a : ℝ) / b) ∧
    -- recovery: for each denominator d ≤ n - 1 the only candidate is ⌈lo d⌉ / d, ...
    (∀ d : ℕ, 1 ≤ d → d ≤ n - 1 → ((⌈lo * d⌉ : ℤ) : ℝ) / d < hi →
      ((⌈lo * d⌉ : ℤ) : ℝ) / d = (a : ℝ) / b) ∧
    -- ... and at the denominator b it is found
    ((⌈lo * b⌉ : ℤ) : ℝ) / b < hi ∧ ((⌈lo * b⌉ : ℤ) : ℝ) / b = (a : ℝ) / b := by sorry

end ChenCapacityTerminals.Exact.Arb
