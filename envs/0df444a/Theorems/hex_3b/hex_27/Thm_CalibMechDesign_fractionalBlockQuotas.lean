-- Prove2me | Theorems.hex_3b.hex_27.Thm_CalibMechDesign_fractionalBlockQuotas
-- name    : CalibMechDesign.fractionalBlockQuotas
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:48:17.910935+00:00
-- url     : https://prove2.me/theorems/3b27a590-81e4-5c06-a501-348817ea9997
-- title:
--   Causal report adjustments with exact finite-block quotas
-- statement:
--   For a target type distribution $f$ and a block of $n$ dates there are effective report lotteries $D_i(\cdot\mid h,m)$ depending only on past reports $h$ and the current report $m$. Along every report history $x$ they satisfy
--   $$\sum_{i<n} D_i(j\mid x_{<i},x_i)=nf(j).$$
--
--   Whenever the raw report counts through the current date are within every quota, the current report is passed through unaltered. This formulation allows irrational frequencies and zero-probability types.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.2, Proposition C.1, equations (C.40)–(C.47). Fixed-block fractional-quota variant of the adjustment argument.

import Mathlib
open Finset

theorem CalibMechDesign.fractionalBlockQuotas {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (n : ℕ) :
    ∃ D : (t : ℕ) → (Fin t → Θ) → Θ → Θ → ℝ,
      (∀ t h m, D t h m ∈ stdSimplex ℝ Θ) ∧
      (∀ (h : Fin n → Θ) j, ∑ i : Fin n, D i.val (fun k => h (k.castLT (by omega))) (h i) j = n * f j) ∧
      (∀ (t : ℕ) (h : Fin t → Θ) (m : Θ), t < n →
        (∀ j, (∑ i, if h i = j then (1:ℝ) else 0) + (if m = j then 1 else 0) ≤ n * f j) →
        ∀ j, D t h m j = if m = j then 1 else 0) := by sorry
