-- Prove2me | Theorems.hex_2d.hex_60.Thm_DynThreshRD_sparse_discounted_envelopes
-- name    : DynThreshRD.sparse_discounted_envelopes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:13:33.284831+00:00
-- url     : https://prove2.me/theorems/2d6096c2-7efa-5290-858b-4c631964d185
-- title:
--   Discounted first and cross-time envelope sums for the one-visit model
-- statement:
--   Every scaled history envelope has expectation twice its scale. Its discounted expectation and the double discounted sum of expected products of square roots are finite.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Assumptions 5(iii) and 6, specialized to the sparse model.

import Definitions.hex_e4.hex_98.Def_DynThreshRD_SparseBounds
import Theorems.hex_6f.hex_e0.Thm_DynThreshRD_sparse_label_envelope
open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_discounted_envelopes (A : ℝ) (hA : 0 ≤ A) :
    (∀ t : ℕ, Measurable (envelope t) ∧ (∀ s : PHist t, 1 ≤ envelope t s) ∧
      (∫⁻ ω, ENNReal.ofReal (A * envelope t (St ω t)) ∂law model 0) = ENNReal.ofReal A * 2) ∧
    (∑' t : ℕ, ENNReal.ofReal ((1/2:ℝ)^t) *
      ∫⁻ ω, ENNReal.ofReal (A * envelope t (St ω t)) ∂law model 0) < ⊤ ∧
    (∑' t : ℕ, ∑' p : ℕ, (if t < p then ENNReal.ofReal ((1/2:ℝ)^(t+p)) *
      ∫⁻ ω, ENNReal.ofReal (Real.sqrt (A * envelope t (St ω t)) *
        Real.sqrt (A * envelope p (St ω p))) ∂law model 0 else 0)) < ⊤ := by sorry
end DynThreshRD
