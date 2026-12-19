-- Prove2me | Theorems.hex_31.hex_df.Thm_DynThreshRD_sparse_density_curvature
-- name    : DynThreshRD.sparse_density_curvature
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:09:54.064302+00:00
-- url     : https://prove2.me/theorems/31df9835-dde9-592d-8bf5-658bf2d0146e
-- title:
--   History-dependent curvature bounds for the one-visit density
-- statement:
--   On the interval from −1/4 to 1/4 every conditional density is twice differentiable and lies below one. A fixed constant times the geometric history envelope bounds its second derivative. Wherever the density is nonconstant on this interval, the period is positive and the conditional outcome return vanishes.
-- source:
--   Counterexample to Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Lemma C.5, p. 49, verification of Assumption 6(i).

import Definitions.hex_e4.hex_98.Def_DynThreshRD_SparseBounds
open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_density_curvature : ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : ℕ) (s : PHist t),
    TwiceDiffOn 0 (1/4) (density t s) ∧
    (∀ x ∈ Icc ((0:ℝ)-1/4) (0+1/4), |d2within 0 (1/4) (density t s) x| ≤ C * envelope t s ∧ density t s x ≤ 1) ∧
    ((∃ v : ℝ, EqOn (density t s) (fun _ => v) (Icc ((0:ℝ)-1/4) (0+1/4))) ∨
      (0 < t ∧ resultY t (label t s) = 0)) := by sorry
end DynThreshRD
