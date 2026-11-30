-- Prove2me | solution 1 for TDudley.chain_telescoping_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:29.548674+00:00
-- url     : https://prove2.me/submissions/2c08cd68-47b2-49c6-bd22-a621177e78f3

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_09.hex_47.Thm_TDudley_telescoping_sum_bound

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
  {pi_map : ℕ → α → α}
  (u : α)
  :
  |X (chain_projection L pi_map u L) - X (chain_projection L pi_map u 1)| ≤
  ∑ k ∈ Finset.range (L - 1), |X (chain_projection L pi_map u (k + 2)) - X (chain_projection L pi_map u (k + 1))| := by
    simpa using
      (telescoping_sum_bound (L := L) hL (gamma := fun k => chain_projection L pi_map u k) (X := X))
end TDudley
