-- Prove2me | solution 1 for TDudley.chain_projection_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:12.998415+00:00
-- url     : https://prove2.me/submissions/b57be616-d4c6-43cf-b861-b74b6df49c9b

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_fd.hex_68.Thm_TDudley_chain_projection_eq_self
import Theorems.hex_c3.hex_f9.Thm_TDudley_chain_telescoping_bound
import Theorems.hex_60.hex_8a.Thm_TDudley_chain_projection_step_bound

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*}
  {X : α → ℝ}
  {L : ℕ} (hL : 1 ≤ L)
  {U : ℕ → Set α}
  (hU_finite : ∀ k, (U k).Finite)
  {pi_map : ℕ → α → α}
  (u : α) (hu : u ∈ U L)
  (h_chain : ∀ k < L, ∀ x ∈ U (k + 1), pi_map k x ∈ U k)
  :
  |X u - X (chain_projection L pi_map u 1)| ≤
  ∑ k ∈ Finset.range (L - 1), (⨆ z ∈ U (k + 2), |X z - X (pi_map (k + 1) z)|) := by
    calc
      |X u - X (chain_projection L pi_map u 1)|
          = |X (chain_projection L pi_map u L) - X (chain_projection L pi_map u 1)| := by
              rw [chain_projection_eq_self]
      _ ≤ ∑ k ∈ Finset.range (L - 1),
          |X (chain_projection L pi_map u (k + 2)) -
            X (chain_projection L pi_map u (k + 1))| :=
              chain_telescoping_bound hL u
      _ ≤ ∑ k ∈ Finset.range (L - 1),
          (⨆ z ∈ U (k + 2), |X z - X (pi_map (k + 1) z)|) := by
              exact Finset.sum_le_sum fun k hk =>
                chain_projection_step_bound hU_finite u hu h_chain k (Finset.mem_range.mp hk)
end TDudley
