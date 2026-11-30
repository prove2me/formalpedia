-- Prove2me | Theorems.hex_44.hex_03.Thm_LeeYangGap_SpectralGap_hurwitz_limit
-- name    : LeeYangGap.SpectralGap.hurwitz_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:54.552042+00:00
-- url     : https://prove2.me/theorems/44039df6-254d-40c7-991d-d18c0c1cf8e6
-- title:
--   Hurwitz-type limit of zero-free entire functions
-- statement:
--   Let $F(s,z)$ be jointly continuous in $(s,z)\in\mathbb R\times\mathbb C$ and entire in $z$ for every fixed $s$. Suppose that for every $s\in(0,1)$ the function $F(s,\cdot)$ has no zero in the disc $|z|<R$, and that $F(1,0)\neq0$. Then
--   $$F(1,z)\neq0\qquad\text{for all }|z|<R.$$
--
--   This is a one-variable form of Hurwitz's theorem (a locally uniform limit of zero-free holomorphic functions is zero-free or identically zero). It is used to pass from strictly Lee–Yang approximants to the boundary case in the zero-freeness argument of Lemma 2.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Lemma 2 (Hurwitz's theorem as used in Wong-Bravyi-Gosset-Liu, Theorem 1 / Corollary 1)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem hurwitz_limit (F : ℝ → ℂ → ℂ) (R : ℝ)
    (hcont : Continuous (fun p : ℝ × ℂ => F p.1 p.2))
    (hdiff : ∀ s : ℝ, Differentiable ℂ (F s))
    (hne : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ < R → F s z ≠ 0)
    (h0 : F 1 0 ≠ 0) :
    ∀ z : ℂ, ‖z‖ < R → F 1 z ≠ 0 := by sorry
end LeeYangGap.SpectralGap
