-- Prove2me | solution 1 for YangMills.WilsonTransfer.quadraticForm_le_half_normSq
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:21:59.824951+00:00
-- url     : https://prove2.me/submissions/0e215463-49d2-4fbf-8a78-792335b767a3

import Definitions.hex_23.hex_eb.Def_NormalizedFiniteTransfer_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.WilsonTransfer

theorem solution {q : ℝ} (_hq : 0 ≤ q) (hq1 : q ≤ 1)
    (x : Fin 2 → ℝ) : quadraticForm q x ≤ (x 0^2 + x 1^2) / 2 := by
  rw [quadraticForm]
  have hdrop : q * (x 0 - x 1)^2 ≤ (x 0 - x 1)^2 := by
    nlinarith [sq_nonneg (x 0 - x 1)]
  nlinarith [sq_nonneg (x 0 + x 1)]
