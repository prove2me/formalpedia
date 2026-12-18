-- Prove2me | Theorems.hex_42.hex_53.Thm_NSWUGHard_MS_hybrid
-- name    : NSWUGHard.MS.hybrid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:56:13.965488+00:00
-- url     : https://prove2.me/theorems/425370a8-a81d-555d-b3b1-ae36fdeb88a9
-- title:
--   Lindeberg hybrid bound for pairwise independent column laws
-- statement:
--   Let $\nu$ be a distribution on $\{0,1,2\}^4$ with uniform two-dimensional marginals and let $g:\{0,1,2\}^R\to[0,1]$. For each coordinate $k$ write $g-E_kg=L_k+H_k$ and let $\ell_k,h_k,a_k\ge0$ satisfy $\mathbb E[L_k^4]\le\ell_k^4$, $\mathbb E[H_k^2]\le h_k^2$, $\mathbb E[(g-E_kg)^2]\le a_k^2$. Then
--   $$\Big|\mathbb E_{\nu^{\otimes R}}\Big[\prod_{j=1}^4g(y^j)\Big]-(\mathbb E g)^4\Big|\le 10\sum_{k=1}^R\big(\ell_k a_k\sqrt{a_k}+h_ka_k\big).$$
--
--   Replacing the column law by the uniform law one coordinate at a time, only third-order terms change; this is the invariance step of Theorem 2.6.
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Theorem 2.6 (Mossel), p. 9; Mossel (GAFA 2010) Sec. 6

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS

noncomputable section
open Classical

namespace NSWUGHard.MS

/-- Lindeberg hybrid bound: replacing a balanced pairwise independent column law `ν` by the uniform
law, one column at a time, changes `E[Π_j g(y^j)]` (for `0 ≤ g ≤ 1`) only through third-order
terms. -/
theorem hybrid {R : ℕ} (ν : (Fin 4 → Fin 3) → ℝ) (hν0 : ∀ w, 0 ≤ ν w) (hν1 : ∑ w, ν w = 1)
    (hνp : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → ∀ s t : Fin 3,
      ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => w j₁ = s ∧ w j₂ = t), ν w = 1 / 9)
    (g : Cube 2 R → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (Lf Hf : Fin R → Cube 2 R → ℝ) (hsplit : ∀ k y, g y - avgAt k g y = Lf k y + Hf k y)
    (ℓ h a : Fin R → ℝ) (hℓ : ∀ k, 0 ≤ ℓ k) (hh : ∀ k, 0 ≤ h k) (ha : ∀ k, 0 ≤ a k)
    (hL : ∀ k, cubeExp (q := 2) (fun y => Lf k y ^ 4) ≤ ℓ k ^ 4)
    (hH : ∀ k, cubeExp (q := 2) (fun y => Hf k y ^ 2) ≤ h k ^ 2)
    (hA : ∀ k, cubeExp (q := 2) (fun y => (g y - avgAt k g y) ^ 2) ≤ a k ^ 2) :
    |∑ W : Fin R → Fin 4 → Fin 3, (∏ i : Fin R, ν (W i)) * ∏ j : Fin 4, g (fun i => W i j) -
        cubeExp (q := 2) g ^ 4| ≤
      10 * ∑ k : Fin R, (ℓ k * a k * Real.sqrt (a k) + h k * a k) := by sorry

end NSWUGHard.MS
