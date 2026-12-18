-- Prove2me | Theorems.hex_3c.hex_42.Thm_SimpleDynMech_cut_compact
-- name    : SimpleDynMech.cut_compact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:22:34.083804+00:00
-- url     : https://prove2.me/theorems/3c42ae50-0f21-55eb-907b-224a0487077b
-- title:
--   Pointwise compactness of finite cutoff mixtures
-- statement:
--   From any sequence of $T$-period profiles whose allocations are convex combinations of $s$ binary thresholds, one can select a common subsequence with a limit of the same form. Convergence holds at every value in each period:
--   $$r_{n_j,t}(v)\to r_t(v).$$
--   Retaining the buy-or-wait decision at limiting thresholds makes the compactness result applicable to arrival measures with atoms.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, compactness of cutoff rules in the proof of Lemma 4, pp. 15–16, applied to the finite mixtures of pp. 16–17.

import Definitions.hex_b5.hex_50.Def_SimpleDynMech_CutMixture
open SimpleDynMech Set Filter
open scoped Topology

theorem SimpleDynMech.cut_compact (T s : ℕ) (f : ℕ → Fin T → ℝ → ℝ) (hf : ∀ n t, CutMixture s (f n t)) :
    ∃ (g : Fin T → ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ t, CutMixture s (g t)) ∧
      ∀ t v, v ∈ Icc (0:ℝ) 1 → Tendsto (fun n => f (φ n) t v) atTop (𝓝 (g t v)) := by sorry
