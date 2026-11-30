-- Prove2me | Theorems.hex_29.hex_4e.Thm_FullHolant_Supplement_lemma_F_4_16_ratio_factors
-- name    : FullHolant.Supplement.lemma_F_4_16_ratio_factors
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:12:16.11013+00:00
-- url     : https://prove2.me/theorems/294ec930-7d2d-53bc-96d1-0ac44bdfa138
-- title:
--   Lemma F.4.16 (ratio construction) — $q_j(z) = h'(\alpha_{j\leftarrow z})/h'(\alpha)$ equals $g_j/g_j(\alpha_j)$ and $h' = h'(\alpha)\bigotimes_j q_j$
-- statement:
--   Let $h'$ be a tensor on $m$ disjoint variable blocks that factors as
--   $$h'(x_1,\dots,x_m) = c\prod_{j=1}^m g_j(x_j)$$
--   for some scalar $c$ and tensors $g_j$ on the blocks. Let $\alpha = (\alpha_1,\dots,\alpha_m)$ be an assignment with $h'(\alpha) \neq 0$, and define on block $j$
--   $$q_j(z) = \frac{h'(\alpha_1,\dots,\alpha_{j-1}, z, \alpha_{j+1},\dots,\alpha_m)}{h'(\alpha)}.$$
--   Then:
--
--   1. $q_j = g_j / g_j(\alpha_j)$ for every $j$;
--   2. $h' = h'(\alpha)\displaystyle\bigotimes_{j=1}^m q_j$, that is, $h'(x) = h'(\alpha)\prod_j q_j(x_j)$ for all $x$.
--
--   In Lemma F.4.16 this replaces an abstract irreducible factorization of the ARS tensor $h' = c^{-1}h$ by factors $q_j$ computed from values of $h'$ itself. The $q_j$ are therefore algebraic and EO whenever $h'$ is, and each can then be rescaled to satisfy ARS exactly.
--
--   **Formalization Note.** Blocks are indexed by `Fin m` with a dependent family of assignment types, and the substituted assignment is `Function.update α j z`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.4.16 ('For each j, choose α_j ∈ supp(g_j), let α = α_1···α_m, and define on the variable block of g_j q_j(z) = h′(α_1,...,α_{j−1}, z, α_{j+1},...,α_m)/h′(α). The chosen support assignments make the denominator nonzero, and q_j = g_j/g_j(α_j). Hence ... h′ = h′(α) ⊗_{j=1}^m q_j.'), pp.F-22–F-23 (PDF pp.40–41).

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp

open Finset

namespace FullHolant.Supplement

theorem lemma_F_4_16_ratio_factors {m : ℕ} {Y : Fin m → Type} (g : (j : Fin m) → Y j → ℂ) (c : ℂ)
    (h : ((j : Fin m) → Y j) → ℂ) (hh : ∀ x, h x = c * ∏ j, g j (x j))
    (α : (j : Fin m) → Y j) (hα : h α ≠ 0) :
    (∀ j z, h (Function.update α j z) / h α = g j z / g j (α j)) ∧
    (∀ x, h x = h α * ∏ j, h (Function.update α j (x j)) / h α) := by sorry

end FullHolant.Supplement
