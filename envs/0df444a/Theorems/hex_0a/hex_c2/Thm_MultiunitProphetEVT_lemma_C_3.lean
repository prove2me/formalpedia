-- Prove2me | Theorems.hex_0a.hex_c2.Thm_MultiunitProphetEVT_lemma_C_3
-- name    : MultiunitProphetEVT.lemma_C_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:49:25.737368+00:00
-- url     : https://prove2.me/theorems/0ac2dfe3-796b-5a05-a8b0-3787adef8b0e
-- title:
--   Lemma C.3 (Linear asymptotic recursion) — bounded $x_n$ with $x_n-x_{n-1}=\frac1n(-ax_{n-1}+b+o(1))$ converges to $b/a$
-- statement:
--   Let $a>0$ and let $(x_n)$ be a bounded sequence with
--   $$x_n-x_{n-1}=\frac1n\big(-a\,x_{n-1}+b+o(1)\big).$$
--   Then $x_n\to b/a$.
--
--   Differences from the source:
--   - encoding: x_n − x_{n−1} = (1/n)(−a x_{n−1} + b + o(1)) → n(x_n − x_{n−1}) + a x_{n−1} − b → 0; reason: the o(1) term is exactly n(x_n − x_{n−1}) + a x_{n−1} − b
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Lemma C.3 (Linear asymptotic recursion), p. A18 (PDF 37)

import Mathlib

namespace MultiunitProphetEVT

open Filter

/-- **Lemma C.3 (Linear asymptotic recursion)** (Kong and Murthy, Multiunit I.I.D. Prophet
Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Lemma C.3, p. A18 (PDF 37)).
Let `a > 0` and let `(x_n)` be a bounded sequence with
`x_n − x_{n−1} = (1/n)(−a x_{n−1} + b + o(1))`. Then `x_n → b/a`.

**Formalization Note.** The `o(1)` term is `ε_n := n (x_n − x_{n−1}) + a x_{n−1} − b`, which is
what the displayed identity forces it to be; the hypothesis is `ε_n → 0`. Bounded means
`|x_n| ≤ C` for all `n`. -/
theorem lemma_C_3 (a b : ℝ) (ha : 0 < a) (x : ℕ → ℝ) (hx : ∃ C : ℝ, ∀ n : ℕ, |x n| ≤ C)
    (hrec : Tendsto (fun n : ℕ => (n : ℝ) * (x n - x (n - 1)) + a * x (n - 1) - b) atTop
      (nhds 0)) :
    Tendsto x atTop (nhds (b / a)) := by sorry

end MultiunitProphetEVT
