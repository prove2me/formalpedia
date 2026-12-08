-- Prove2me | Theorems.hex_46.hex_13.Thm_LoeffenRenaud2010_Bridges_barrier_clip_regularity
-- name    : LoeffenRenaud2010.Bridges.barrier_clip_regularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:54:07.905909+00:00
-- url     : https://prove2.me/theorems/46137612-0db1-5ce2-bae5-aff2ae2fe18e
-- title:
--   A tangent barrier clip preserves C¹ regularity and locally Lipschitz slopes
-- statement:
--   Across the barrier, compare the interior slope to its tangent value, then use the constant exterior slope.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_clip_regularity (g : ℝ → ℝ) (b : ℝ) (hb : 0 < b)
    (hC : ContDiffOn ℝ 1 g (Ioi 0))
    (hL : LoeffenRenaud2010.LocallyLipschitzDerivative g) (htan : HasDerivAt g 1 b) :
    let v := fun t => if t ≤ b then g t else t-b+g b
    ContDiffOn ℝ 1 v (Ioi 0) ∧ LoeffenRenaud2010.LocallyLipschitzDerivative v := by
  sorry
