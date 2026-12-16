-- Prove2me | Theorems.hex_47.hex_da.Thm_ChalmersZiegler2026_equalisation
-- name    : ChalmersZiegler2026.equalisation
-- status  : Open
-- author  : @ichxorya
-- created : 2026-12-16T11:43:19.629205+00:00
-- url     : https://prove2.me/theorems/47da48b3-0421-59d8-9177-a0f9bb71f0b6
-- title:
--   Proposition 2.2 (Equalisation): $NR^N$ equilateral points with $d/n \le Cd_0/S+1/N+S/R$
-- statement:
--   This is Proposition 2.2 (Equalisation) of Chalmers and Ziegler.
--
--   Let $V=\mathbb F_2^n$, $N=|V|=2^n$, identify $V$ with its dual through the dot product and write $\chi_b(x)=(-1)^{b\cdot x}$ and $\Delta g=g(x)-g(y)$ as usual. Suppose we are given
--
--   1. an integer $C>0$ and nonnegative integer weights $(e_b)_{b\in V}$ with $e_0=0$ such that every nonzero $e_b$ divides $C$;
--   2. a map $f_0\colon V\to\mathbb R^{d_0}$ with
--   $$\|f_0(x)-f_0(y)\|_1=\sum_{b\in V}e_b\,(\Delta\chi_b)^2\qquad(x,y\in V);$$
--   3. total weight $S=\sum_b e_b>0$.
--
--   Then for every power of two $R\ge\max\{N,S\}$ there exist a dimension $d>0$ and a set $A\subset\mathbb R^d$ of $|A|=NR^N$ points, any two distinct points of which are at $\ell_1$ distance $1$, such that
--   $$\frac{d}{|A|}\le\frac{Cd_0}{S}+\frac1N+\frac SR.$$
--
--   The proposition converts a map whose character weights are unequal (but divide a common $C$) into a genuinely equilateral set, at a dimension cost controlled by the average weight per coordinate $S/d_0$. Combined with Proposition 2.1 it proves Theorem 1.1.
--
--   **Formalization Note** $V$ is `Fin n → ZMod 2`, characters are `binChar`, and equilateral means `IsL1Equilateral` (common distance $1$); the paper's points have common distance $2Cn$ and are rescaled. The power of two is written $R=2^t$ for some $t\in\mathbb N$, and the sums $S$ are natural numbers cast to $\mathbb R$.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), https://arxiv.org/abs/2612.20038, Section 2, Proposition 2.2 (Equalisation), proved in Section 4.

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026

theorem equalisation (n d₀ C : ℕ) (hC : 0 < C)
    (f₀ : (Fin n → ZMod 2) → (Fin d₀ → ℝ)) (e : (Fin n → ZMod 2) → ℕ)
    (he0 : e 0 = 0) (hdiv : ∀ b, e b ≠ 0 → e b ∣ C)
    (hf : ∀ x y, l1dist (f₀ x) (f₀ y) = ∑ b, (e b : ℝ) * (binChar b x - binChar b y) ^ 2)
    (hS : 0 < ∑ b, e b) (R : ℕ) (hR : ∃ t : ℕ, R = 2 ^ t) (hRN : 2 ^ n ≤ R)
    (hRS : ∑ b, e b ≤ R) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Finset (Fin d → ℝ),
      A.card = 2 ^ n * R ^ (2 ^ n) ∧ IsL1Equilateral A ∧
      (d : ℝ) / A.card ≤ (C * d₀ : ℝ) / (∑ b, e b : ℕ) + 1 / (2 ^ n : ℝ) + (∑ b, e b : ℕ) / (R : ℝ) := by
  sorry

end ChalmersZiegler2026
