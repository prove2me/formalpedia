-- Prove2me | solution 1 for BrownOzawa268.folner_to_positive_definite
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:31.548187+00:00
-- url     : https://prove2.me/submissions/c29eef92-cc23-4a1b-bca6-80988da562a6

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Definitions.hex_8e.hex_68.Def_BrownOzawa_BrownOzawa268
import Theorems.hex_e3.hex_68.Thm_BrownOzawa268_approximate

open BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]
theorem solution [Countable G] (h : Folner G) :
    ∃ u : ℕ → G → ℂ, (∀ n, u n 1 = 1 ∧ (Function.support (u n)).Finite ∧
      PositiveDefinite (u n)) ∧ ∀ g, Tendsto (fun n => u n g) atTop (𝓝 1) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat G
  choose u hu hs hp hd using fun n : ℕ =>
    approximate h ((range n).image f) (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity)
  refine ⟨u, fun n => ⟨hu n, hs n, hp n⟩, fun g => ?_⟩
  obtain ⟨k, rfl⟩ := hf g
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop k, ht.eventually (gt_mem_nhds he)] with n hn hn'
  exact (hd n (f k) (mem_image.mpr ⟨k, mem_range.mpr hn, rfl⟩)).trans hn'
