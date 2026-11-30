-- Prove2me | Theorems.hex_12.hex_65.Thm_MinimaxAltRegret_Main_disk_product_lower_bound
-- name    : MinimaxAltRegret.Main.disk_product_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:19:00.033802+00:00
-- url     : https://prove2.me/theorems/126572e4-5367-492e-a12e-71d606829886
-- title:
--   Direct-product lifting of a disk lower bound
-- statement:
--   Let $D=\{z\in\mathbb R^2:\|z\|_2\le1\}$ be the unit disk and $c\in\mathbb R$. Suppose that for every horizon $H\ge5$ there is a finitely supported oblivious distribution $P_H$ over sequences of continuous convex losses $g_1,\dots,g_H:D\to[0,1]$ such that every possibly randomized learner on $D$ has integrable alternating regret and
--
--   $$\mathbb E_{g_{1:H}\sim P_H}\,\mathbb E\bigl[\mathrm{Reg}^{\mathrm{alt}}_H\bigr]\ge c\log H .$$
--
--   Let $d\ge2$, $m=\lfloor d/2\rfloor$, $T\ge 5m$, $H=\lfloor T/m\rfloor$, and let $X\subseteq\mathbb R^d$ be the product domain in which every coordinate pair $(x_{2k-1},x_{2k})$, $k\le m$, lies in $D$ and, for odd $d$, the last coordinate lies in $[-1,1]$. Then for every possibly randomized learner on $X$ there is a fixed sequence of continuous convex losses $f_1,\dots,f_T:X\to[0,1]$ whose alternating regret $R_T$ is integrable with
--
--   $$\mathbb E[R_T]\;\ge\;m\,c\,\log H .$$
--
--   This is the direct-product step (44)-(48) in the proof of Theorem 4.1: round block $k$ plays an independent copy of the disk instance on the coordinate pair $k$, the alternating regret splits across blocks, and the disk bound applies to each block conditionally on the earlier blocks.
--
--   **Formalization Note** Coordinates are zero-based (pairs $(2k,2k+1)$, $k<\lfloor d/2\rfloor$); the hypothesis `hdisk` is the second conjunct of `lemma_B_1` with the constant left free.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed pp. 20-21 (PDF pp. 21-22), proof of Theorem 4.1, long-horizon regime, Eqs. (44)-(48)

import Mathlib
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem disk_product_lower_bound (c : ℝ)
    (hdisk : ∀ H : ℕ, 5 ≤ H →
      ∃ (N : ℕ) (env : FiniteEnvironment (Point 2 → ℝ) N), 0 < N ∧
        (∀ j, continuousLosses01 unitDisk H (env.sequence j)) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (learner : HistoryLearner unitDisk (Point 2 → ℝ) Ω),
          (∀ j, Integrable (fun ω => alternatingRegret unitDisk H (env.sequence j)
            (fun t => (response learner (env.sequence j) t ω).val)) μ) ∧
          c * Real.log (H : ℝ) ≤
            ∑ j, env.weight j * ∫ ω, alternatingRegret unitDisk H (env.sequence j)
              (fun t => (response learner (env.sequence j) t ω).val) ∂μ) :
    ∀ (d T : ℕ), 2 ≤ d → 5 * (d / 2) ≤ T → ∀ X : Set (Point d),
      X = {x | (∀ k < d/2, (coordinate x (2*k))^2 + (coordinate x (2*k+1))^2 ≤ 1) ∧
        (d % 2 = 1 → |coordinate x (d-1)| ≤ 1)} →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (learner : HistoryLearner X (Point d → ℝ) Ω),
        ∃ f : ℕ → Point d → ℝ, continuousLosses01 X T f ∧
          Integrable (fun ω => alternatingRegret X T f
            (fun t => (response learner f t ω).val)) μ ∧
          ((d / 2 : ℕ) : ℝ) * (c * Real.log ((T / (d / 2) : ℕ) : ℝ)) ≤
            ∫ ω, alternatingRegret X T f (fun t => (response learner f t ω).val) ∂μ := by sorry
end MinimaxAltRegret.Main
