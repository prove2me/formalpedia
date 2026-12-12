-- Prove2me | Theorems.hex_31.hex_2c.Thm_GaussEITomo_lemma_13
-- name    : GaussEITomo.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:17.894748+00:00
-- url     : https://prove2.me/theorems/312cdfc4-a6ed-511a-b79f-467ac90a8e3b
-- title:
--   Lemma 13 — recurrence $a_{k+1}\le\sqrt{5/3+2a_k/3}$: (S119), $a_k\le2$ threshold, $a_{10}\le2$ (corrected: excludes $a_0\in(7/2,4)$ at $k=1$, $a_0\in(127/8,16)$ at $k=2$)
-- statement:
--   Let $(a_k)_{k\in\mathbb N}$ be positive reals with $a_{k+1}\le\sqrt{5/3+(2/3)a_k}$ for all $k$ (S118). Then:
--
--   1. for every $k\ge0$ with $a_k\ge2$, $a_k\le\sqrt{7/3}\cdot a_0^{1/2^k}$ (S119);
--   2. if $a_0>1$ and $k>\log_2(\log_2a_0)$, then $a_k\le2$, provided $a_0\le7/2$ when $k=1$ and $a_0\le127/8$ when $k=2$;
--   3. if $a_0\le10^{300}$, then $a_{10}\le2$.
--
--   Differences from the source:
--   - correction: if $k>\log_2(\log_2a_0)$ then $a_k\le2$ → the same, with the extra conditions $a_0\le7/2$ at $k=1$ and $a_0\le127/8$ at $k=2$; reason: the printed clause is false exactly on the windows $k=1$, $a_0\in(7/2,4)$ and $k=2$, $a_0\in(127/8,16)$: e.g. $a_0=3.99$, $k=1>\log_2\log_2 3.99\approx0.997$, $a_1=\sqrt{5/3+2\cdot3.99/3}\approx2.080>2$, and $a_0=15.9$, $k=2$, $a_2\approx2.0004$; since $g(a)=\sqrt{5/3+2a/3}$ is increasing, $a_k\le g^k(a_0)$, and $g^k(a_0)\le2$ iff $a_0\le T_k$ with $T_0=2$, $T_{k+1}=\frac32T_k^2-\frac52$ ($T_1=7/2$, $T_2=127/8$, $T_k\ge2^{2^k}$ for $k\ge3$), so nothing else is excluded; the repair implies the threshold $k\ge\log_2(\log_2a_0/\log_2(4/3))$ the proof derives from (S121), p. 27
--   - encoding: $\log_2(\log_2 a_0)$ for positive $a_0$ → the hypothesis $a_0>1$ in clause 2; reason: $\log_2\log_2a_0$ is undefined for $a_0\le1$; only undefined cases are excluded
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Lemma 13, p. 27, Eqs. (S118)-(S121)

import Mathlib

namespace GaussEITomo

/-- **Lemma 13 (recurrence relation), clause (ii) corrected.** arXiv:2508.14979v2, Lemma 13,
p. 27, Eqs. (S118)-(S121).

Let `(a_k)_{k ∈ ℕ}` be positive reals with `a_{k+1} ≤ √(5/3 + (2/3) a_k)` for all `k` (S118).
1. For every `k ≥ 0` with `a_k ≥ 2`, `a_k ≤ √(7/3) · a₀^{1/2^k}` (S119).
2. (corrected) If `a₀ > 1` and `k > log₂(log₂ a₀)`, then `a_k ≤ 2`, except in the two windows
   `k = 1, a₀ ∈ (7/2, 4)` and `k = 2, a₀ ∈ (127/8, 16)` where the printed clause fails: for
   `k = 1` it is required that `a₀ ≤ 7/2`, for `k = 2` that `a₀ ≤ 127/8`.
3. If `a₀ ≤ 10³⁰⁰`, then `a₁₀ ≤ 2`.

**Formalization Note.** As printed, clause 2 reads "if `k > log₂(log₂ a₀)` then `a_k ≤ 2`"; this
fails for `a₀ = 3.99`, `k = 1`, `a₁ = √(5/3 + 2·3.99/3) ≈ 2.080`, and for `a₀ = 15.9`, `k = 2`,
`a₂ ≈ 2.0004`. With `g(a) = √(5/3 + 2a/3)` increasing, `a_k ≤ gᵏ(a₀)`, and `gᵏ(a₀) ≤ 2` iff
`a₀ ≤ T_k`, `T₀ = 2`, `T_{k+1} = (3/2) T_k² − 5/2`: `T₁ = 7/2 < 4`, `T₂ = 127/8 < 16`, and
`T_k ≥ 2^{2^k}` for every `k ≥ 3` (`T₃ ≈ 375.5 ≥ 256`). So the printed clause fails exactly on the
two windows excluded here, and holds everywhere else. This clause implies the threshold the proof
derives from (S121), `k ≥ log₂(log₂ a₀ / log₂(4/3))`. `a₀ > 1` makes `log₂ log₂ a₀` defined. -/
theorem lemma_13 (a : ℕ → ℝ) (hpos : ∀ k, 0 < a k)
    (hrec : ∀ k, a (k + 1) ≤ Real.sqrt (5 / 3 + 2 / 3 * a k)) :
    (∀ k : ℕ, 2 ≤ a k → a k ≤ Real.sqrt (7 / 3) * a 0 ^ ((1 : ℝ) / 2 ^ k)) ∧
    (∀ k : ℕ, 1 < a 0 → Real.logb 2 (Real.logb 2 (a 0)) < k →
      (k = 1 → a 0 ≤ 7 / 2) → (k = 2 → a 0 ≤ 127 / 8) → a k ≤ 2) ∧
    (a 0 ≤ 10 ^ 300 → a 10 ≤ 2) := by sorry

end GaussEITomo
