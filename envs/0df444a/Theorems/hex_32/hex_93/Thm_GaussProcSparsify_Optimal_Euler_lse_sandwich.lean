-- Prove2me | Theorems.hex_32.hex_93.Thm_GaussProcSparsify_Optimal_Euler_lse_sandwich
-- name    : GaussProcSparsify.Optimal.Euler.lse_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:41:38.879946+00:00
-- url     : https://prove2.me/theorems/32938852-76c4-55ab-b8b3-018b561bc791
-- title:
--   Soft-maximum sandwich: $\max x\le \mathrm{lse}_\beta(x)\le \max x+\log|I|/\beta$
-- statement:
--   Let $I$ be a finite nonempty index set, $\beta>0$ and $x\in\mathbb R^I$. The soft maximum $\operatorname{lse}_\beta(x)=\frac1\beta\log\sum_{i\in I}e^{\beta x_i}$ satisfies
--   $$\max_{i\in I}x_i\;\le\;\operatorname{lse}_\beta(x)\;\le\;\max_{i\in I}x_i+\frac{\log|I|}{\beta}.$$
--
--   This is the sandwich used twice in the proof of Theorem 1 (PDF p. 18) to compare the softmax interpolation $H_0,H_1$ with the hard maxima $\max_t g\cdot t$ and $\max_t\{g\cdot\Pi(t)+a_t(1)\}$.
-- source:
--   Nadimpalli, Optimal Sparsification of Gaussian Processes (STOC 2027 #163), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/163.pdf, PDF p. 18 (proof of Theorem 1, bounds on H_0 and H_1)

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler

open MeasureTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler

theorem GaussProcSparsify.Optimal.Euler.lse_sandwich {ι : Type} [Fintype ι] [Nonempty ι]
    (β : ℝ) (hβ : 0 < β) (x : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty x ≤ lse β x ∧
      lse β x ≤ Finset.univ.sup' Finset.univ_nonempty x + Real.log (Fintype.card ι) / β := by sorry
