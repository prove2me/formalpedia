-- Prove2me | Theorems.hex_2d.hex_85.Thm_AHU_Arith_lemma_8_7
-- name    : AHU.Arith.lemma_8_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:28.477937+00:00
-- url     : https://prove2.me/theorems/2d8551f4-520d-5837-8d49-a5f35fcf87e0
-- title:
--   Lemma 8.7 — R^{(f,g)}_{0,l(⌈(n+k)/2⌉)} = R^{(f1,g1)}_{0,l(⌈(n−k)/2⌉)}
-- statement:
--   Over a field, let $f=f_1x^k+f_2$ and $g=g_1x^k+g_2$ with $\mathrm{DEG}(f_2)<k$, $\mathrm{DEG}(g_2)<k$, $\mathrm{DEG}(f)=n$ and $\mathrm{DEG}(g)<\mathrm{DEG}(f)$. Then $R^{(f,g)}_{0,l(\lceil(n+k)/2\rceil)}=R^{(f_1,g_1)}_{0,l(\lceil(n-k)/2\rceil)}$, where each $l$ is taken in the remainder sequence of its own pair, for every $k\le n-2$ (the range in which both indices are defined).
--
--   Differences from the source:
--   - reading: R^{(f,g)}_{0,l(⌈(n+k)/2⌉)} and R^{(f_1,g_1)}_{0,l(⌈(n−k)/2⌉)} → ell f g ((n + k + 1) / 2) and ell f₁ g₁ ((n − k + 1) / 2); reason: each l refers to the remainder sequence of the pair in the superscript, as the sentence after the lemma ("the quotients of the remainder sequences for (f, g) and (f_1, g_1) agree") states
--   - encoding: k unrestricted → k + 2 ≤ n; reason: l(i) requires DEG(a_0) > i; l(⌈(n+k)/2⌉) for (f, g) and l(⌈(n−k)/2⌉) for (f_1, g_1) (DEG(f_1) = n − k) are both defined exactly when k ≤ n − 2, so only undefined cases are excluded
--   - encoding: l(i), the unique index with DEG(a_l) > i ≥ DEG(a_{l+1}) → ell (least j with DEG(a_{j+1}) ≤ i), ceilings as (n ± k + 1)/2 in ℕ; reason: equal to the book's l whenever it is defined
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 8.7, p. 306

import Mathlib
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq
import Definitions.hex_b2.hex_4c.Def_AHU_Arith_Rmat
import Definitions.hex_25.hex_ca.Def_AHU_Arith_ell

open Polynomial

namespace AHU.Arith

/-- Lemma 8.7 (p. 306), Aho, Hopcroft & Ullman (1974): over a field, let `f = f₁ x^k + f₂` and
`g = g₁ x^k + g₂` with `DEG(f₂) < k`, `DEG(g₂) < k`, `DEG(f) = n` and `DEG(g) < DEG(f)`.  Then
`R^{(f,g)}_{0, l(⌈(n+k)/2⌉)} = R^{(f₁,g₁)}_{0, l(⌈(n−k)/2⌉)}`, where each `l` refers to the
remainder sequence of its own pair.  The hypothesis `k + 2 ≤ n` is exactly the condition under
which both indices `l(⌈(n+k)/2⌉)` (for `(f, g)`) and `l(⌈(n−k)/2⌉)` (for `(f₁, g₁)`) are defined. -/
theorem lemma_8_7 {K : Type*} [Field K] (f f₁ f₂ g g₁ g₂ : K[X]) (k n : ℕ)
    (hf : f = f₁ * X ^ k + f₂) (hf₂ : f₂.degree < k)
    (hg : g = g₁ * X ^ k + g₂) (hg₂ : g₂.degree < k)
    (hn : f.degree = n) (hgf : g.degree < f.degree) (hk : k + 2 ≤ n) :
    Rmat f g 0 (ell f g ((n + k + 1) / 2)) = Rmat f₁ g₁ 0 (ell f₁ g₁ ((n - k + 1) / 2)) := by sorry

end AHU.Arith
