-- Prove2me | Theorems.hex_2c.hex_f6.Thm_NoisyStorageOT_threshold_0029
-- name    : NoisyStorageOT.threshold_0029
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:52.718857+00:00
-- url     : https://prove2.me/theorems/2cf693a4-d278-5e65-9f6a-4074cedf5ea4
-- title:
--   Sec. III.A: against the Breidbart attack the bound (6) vanishes when $h(p_{error})<2\log(\tfrac12+\tfrac1{2\sqrt2})\log(3/4)$, which on $[0,\tfrac12]$ is $p_{error}<p^*$ with $0.029<p^*<0.0291$
-- statement:
--   Let $\Delta_B=\tfrac12+\tfrac1{2\sqrt2}$ (Breidbart value, Theorem 2 for $r<1/\sqrt2$), $T=2\log_2\Delta_B\cdot\log_2(3/4)\approx0.1896$ and $h$ the binary entropy.
--
--   1. For every $p_{error}\in[0,\tfrac12)$ with $h(p_{error})<T$ and every $\ell$, the right-hand side of Eq. (6) with $\Delta_{\max}=\Delta_B$, $2^{\ell/2-1+h(p_{error})m/4}\,\Delta_B^{(\log_2(4/3)/2)m}$, tends to $0$ as $m\to\infty$.
--   2. There is $p^*$ with $0.029<p^*<0.0291$ such that, for every $p\in[0,\tfrac12]$, $h(p)<T$ if and only if $p<p^*$.
--
--   Differences from the source:
--   - reading: $\log(4/3)$ → $\log_2(4/3)$; reason: logarithms are base 2 throughout the paper (binary entropy, Lemma 4's proof needs $p^{-\lambda}+p^{1-\lambda}=2$ at $p=1/2$)
--   - reading: "our protocol is secure as long as $h(p_{error})<2\log(\tfrac12+\tfrac1{2\sqrt2})\log(3/4)$" → the bound (6) with $\Delta_{\max}=\Delta_B$ tends to $0$ as $m\to\infty$ for fixed $\ell$; reason: 'secure' in the paper means the security bound (6) becomes negligible; Theorem 2 gives $\Delta_{\max}=\Delta_B$ for $r<1/\sqrt2$
--   - reading: "we require that $p_{error}\lessapprox0.029$" → $h(p)<T\iff p<p^*$ on $[0,\tfrac12]$ with $0.029<p^*<0.0291$; reason: '$\lessapprox$' is an approximation; the exact threshold is $p^*\approx0.029055>0.029$, so '$p<0.029$ iff secure' would be false
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. III.A, depolarizing threshold p_error ⪅ 0.029 (p. 6)

import Mathlib
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

/-!
# NoisyStorageOT.threshold_0029

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Sec. III.A, the depolarizing threshold `p_error ⪅ 0.029` (p. 6).

"Let us assume that `r < 1/√2` for the storage noise. According to Theorem 2, Bob's optimal attack
is to measure each qubit individually in the Breidbart basis. In this case, our protocol is secure
as long as `h(p_error) < 2 log(1/2 + 1/(2√2)) log(3/4)`. Hence, we require that `p_error ⪅ 0.029`."

(a) With `Δ_max = Δ_B = 1/2 + 1/(2√2)` the right-hand side of Eq. (6) tends to `0` as `m → ∞`
(fixed `ℓ`) whenever `h(p_error) < T := 2 log₂ Δ_B log₂(3/4)`. (b) On `[0, 1/2]` the condition
`h(p) < T` is `p < p*` for a threshold `0.029 < p* < 0.0291`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem threshold_0029 :
    (∀ perr : ℝ, 0 ≤ perr → perr < 1 / 2 →
      WildeQIT.binaryEntropy perr <
        2 * Real.logb 2 (1 / 2 + 1 / (2 * Real.sqrt 2)) * Real.logb 2 (3 / 4) →
      ∀ ℓ : ℕ, Filter.Tendsto (fun m : ℕ =>
        (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1 + WildeQIT.binaryEntropy perr * (m : ℝ) / 4) *
          (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ (Real.logb 2 (4 / 3) / 2 * (m : ℝ)))
        Filter.atTop (nhds 0)) ∧
    ∃ pstar : ℝ, (0.029 : ℝ) < pstar ∧ pstar < 0.0291 ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 / 2 →
        (WildeQIT.binaryEntropy p <
            2 * Real.logb 2 (1 / 2 + 1 / (2 * Real.sqrt 2)) * Real.logb 2 (3 / 4) ↔
          p < pstar) := by sorry

end NoisyStorageOT
