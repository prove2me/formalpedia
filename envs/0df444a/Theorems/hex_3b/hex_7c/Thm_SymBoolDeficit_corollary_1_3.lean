-- Prove2me | Theorems.hex_3b.hex_7c.Thm_SymBoolDeficit_corollary_1_3
-- name    : SymBoolDeficit.corollary_1_3
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T18:37:00.902949+00:00
-- url     : https://prove2.me/theorems/3b7c3cbd-ac2e-52a7-a346-650e5f39f0a3
-- title:
--   Corollary 1.3: minimum Fourier degree of balanced symmetric sign functions
-- statement:
--   Let $u:\{0,1\}^n\to\{-1,1\}$ be symmetric (its value depends only on the Hamming weight), with Fourier coefficients $\widehat u(S)=2^{-n}\sum_xu(x)(-1)^{\sum_{i\in S}x_i}$ for $S\subseteq[n]$. Call $u$ balanced if $\widehat u(\varnothing)=0$, and let $\chi_{[n]}(x)=(-1)^{|x|}$ be the parity function.
--
--   **Corollary.** There is an absolute constant $C>0$ such that, for every positive integer $n$, every balanced symmetric $u:\{0,1\}^n\to\{-1,1\}$ other than $\chi_{[n]}$ and $-\chi_{[n]}$ has $\widehat u(S)\neq0$ for some $S\subseteq[n]$ with
--   $$1\le|S|\le C\,n^{1/3}(\log n)^{2/3}.$$
--
--   The smallest size of a nonempty set in the Fourier support is the minimum Fourier degree, which governs learning algorithms for symmetric juntas (Mossel–O'Donnell–Servedio).
-- source:
--   X. Sun, C. Wang, *Degree Lower Bounds for Symmetric Boolean Functions: Breaking the Prime-Gap Barrier*, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446v1, Section 1.2, Corollary 1.3

import Mathlib
import Definitions.hex_aa.hex_cc.Def_SymBoolDeficit_Cube

namespace SymBoolDeficit
theorem corollary_1_3 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ u : Cube n → ℝ,
      (∀ x, u x = 1 ∨ u x = -1) → IsSymmetric u → fourierCoeff u ∅ = 0 →
      u ≠ parity → u ≠ (fun x => -parity x) →
      ∃ S : Cube n, fourierCoeff u S ≠ 0 ∧ 1 ≤ S.card ∧
        (S.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by sorry
end SymBoolDeficit
