-- Prove2me | Theorems.hex_08.hex_e3.Thm_ExactEmbezzlement_lemma_4_14
-- name    : ExactEmbezzlement.lemma_4_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:09.433163+00:00
-- url     : https://prove2.me/theorems/08e39b41-4c63-5e43-b3a2-14e1b8fe1dff
-- title:
--   Lemma 4.14 — a unique root in $(0,1)$
-- statement:
--   Let $d\ge2$ and $p\in\mathbb Z[x]$ with $p(0)=-1$, $p(1)=d-1$ and no negative coefficient except the constant one. Then $p$ has exactly one root in $(0,1)$.
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Lemma 4.14, p. 28 (PDF page 28)

import Mathlib

namespace ExactEmbezzlement

/-- Lemma 4.14 (arXiv:2605.22713v2, p. 28): for `d ≥ 2` and `p ∈ ℤ[x]` with `p(0) = −1`,
`p(1) = d − 1` and no negative coefficient except the constant one, `p` has exactly one root in
`(0, 1)`. -/
theorem lemma_4_14 (d : ℕ) (hd : 2 ≤ d) (p : Polynomial ℤ) (h0 : p.eval 0 = -1)
    (h1 : p.eval 1 = (d : ℤ) - 1) (hcoeff : ∀ n, 1 ≤ n → 0 ≤ p.coeff n) :
    ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧ Polynomial.aeval x p = 0 := by sorry

end ExactEmbezzlement
