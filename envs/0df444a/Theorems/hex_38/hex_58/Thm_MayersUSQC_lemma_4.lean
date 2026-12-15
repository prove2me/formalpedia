-- Prove2me | Theorems.hex_38.hex_58.Thm_MayersUSQC_lemma_4
-- name    : MayersUSQC.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:44.372481+00:00
-- url     : https://prove2.me/theorems/385880fa-008d-53f0-bc56-3bde2de0c8e4
-- title:
--   Lemma 4 (corrected: $m+r\le(1-\tau)n$) — $d_W>H^{-1}(1-\frac{m+r}n-\tau)\,n$ with probability $>1-2^{-\tau n}$ over a random $K$
-- statement:
--   Let $\tau>0$, let $F$ be any fixed $r\times n$ parity check matrix and $K$ a uniformly random $m\times n$ binary matrix, and assume $m+r\le(1-\tau)n$. Then the minimal weight $d_W$ of $G^*$ (the combinations of rows of $F$ and $K$ that contain at least one row of $K$; $d_W=+\infty$ if $G^*$ is empty) satisfies
--   $$\Pr_K\Big(d_W>H^{-1}\Big(1-\frac{m+r}n-\tau\Big)n\Big)>1-\lambda,\qquad\lambda=2^{-\tau n},$$
--   with $H$ the binary entropy in bits and $H^{-1}$ its inverse on $[0,1/2]$.
--
--   Differences from the source:
--   - correction: any τ > 0, r and m → the added hypothesis m + r ≤ (1 − τ) n; reason: H^{−1} is defined on [0, 1] only; the proof (pp. 360–361) needs d‴ = H^{−1}(1 − (r + m)/n − τ) n with |S| ≤ 2^{H(d‴/n) n} = 2^{n − r − m − τn}. Excluded cases: m + r > (1 − τ) n, where the printed bound is undefined (for m + r > n some combination is 0, so no nonnegative value would make it true)
--   - reading: G* = C^⊥[F, K] − C^⊥[F], "the linear combinations of rows in F and K which contain at least one row in K" (p. 360) → G* = {uF + wK | w ≠ 0}; it equals the set difference when the rows of K are independent modulo those of F and contains 0 otherwise; reason: p. 360 remarks that d_W > 0 implies the rows of K are linearly independent, which holds only under this reading; the proof of Lemma 4 bounds exactly this event. Under the set-difference reading Corollary 1 is false (DISPROOF.md)
--   - encoding: K a randomly chosen m × n binary matrix; d_W = +∞ when G* is empty → the fraction of the 2^{mn} matrices K with dWGt F K (H^{−1}(…) n); dWGt holds vacuously when G* is empty; reason: uniform probability on a finite set
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Lemma 4, p. 360

import Mathlib
import Definitions.hex_88.hex_0f.Def_MayersUSQC_Codes

namespace MayersUSQC

open Classical in
/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Lemma 4 (p. 360), corrected: consider any `τ > 0`
and any fixed `r × n` parity check matrix `F`, and let `K` be a uniformly random `m × n` binary
matrix. If `m + r ≤ (1 − τ) n` (so that the argument of `H^{−1}` lies in `[0, 1]`, its domain),
then the minimal weight `d_W` of `G* = C^⊥[F, K] − C^⊥[F]` is greater than
`H^{−1}(1 − (m + r)/n − τ) n` with probability greater than `1 − λ`, `λ = 2^{−τ n}`.
`H` is the binary entropy in bits and `H^{−1}` its inverse on `[0, 1/2]`; `d_W = +∞` when `G*` is
empty. The probability over `K` is the fraction of the `2^{mn}` matrices. -/
theorem lemma_4 {n r m : ℕ} (τ : ℝ) (hτ : 0 < τ) (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (hmr : ((m : ℝ) + r) ≤ (1 - τ) * n) :
    1 - (2 : ℝ) ^ (-(τ * n)) <
      ((Finset.univ.filter fun K : Matrix (Fin m) (Fin n) (ZMod 2) =>
          dWGt F K (H2inv (1 - ((m : ℝ) + r) / n - τ) * n)).card : ℝ) / (2 : ℝ) ^ (m * n) := by sorry

end MayersUSQC
