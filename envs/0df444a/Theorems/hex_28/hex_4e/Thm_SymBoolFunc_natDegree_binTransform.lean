-- Prove2me | Theorems.hex_28.hex_4e.Thm_SymBoolFunc_natDegree_binTransform
-- name    : SymBoolFunc.natDegree_binTransform
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:02.767203+00:00
-- url     : https://prove2.me/theorems/284ef977-4067-5ad9-b41a-56ce608cdd5c
-- title:
--   Lemma 3.3(a) (The binomial transform preserves degree)
-- statement:
--   Let $n\ge1$ be an integer and let $f\in\mathbb C[x]$ be a *test*, i.e. a complex polynomial with $\deg f\le n$. Its **binomial transform** is the polynomial
--   $$(\mathcal B f)(x)=\sum_{k=0}^n\binom nk\Bigl(\frac{n-x}{2n}\Bigr)^k\Bigl(\frac{n+x}{2n}\Bigr)^{n-k}f(n-2k).$$
--   Then
--   $$\deg \mathcal B f=\deg f .$$
--
--   This is the degree part of Lemma 3.3(a) (the transform is triangular with nonzero diagonal, hence a bijection on polynomials of degree at most $n$). It lets degree conditions on tests be read off from their transforms, which is how tests with prescribed zeros at the coordinates $x_\lambda$ of roots are built later (e.g. the endpoint test of Section 9).
--
--   **Formalization Note.** Degrees are Lean `natDegree`s, so for $f=0$ the statement reads $0=0$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.4, Lemma 3.3(a) (first assertion). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/BinomialTransform.lean#L149-L213

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform

namespace SymBoolFunc

open Polynomial Finset

theorem natDegree_binTransform {n : ℕ} (hn : 0 < n) {f : ℂ[X]} (hf : f.natDegree ≤ n) :
    (binTransform n f).natDegree = f.natDegree := by sorry

end SymBoolFunc
