-- Prove2me | solution 1 for BookProof.QuantumGravityDensitized.qgSymbol_eq_metric_form
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:00:46.612154+00:00
-- url     : https://prove2.me/submissions/7e4a198a-a23c-4a9d-968d-a4277e968008

import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open BookProof.QuantumGravityDensitized
theorem solution {n : ℕ} (xi : Fin n → ℝ) (xiY : ℝ) :
    qgSymbol xi xiY
      = ∑ i, ∑ j, qgMetric n i j * qgMomenta xi xiY i * qgMomenta xi xiY j := by
  classical
  have hdiag : (∑ i, ∑ j, qgMetric n i j * qgMomenta xi xiY i * qgMomenta xi xiY j)
      = ∑ i : Fin (n + 1), (if i = Fin.last n then -(1 / 24 : ℝ) else 1 / 16) * qgMomenta xi xiY i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [qgMetric, Matrix.diagonal_apply, pow_two, mul_assoc]
  rw [hdiag, Fin.sum_univ_castSucc]
  simp [qgSymbol, qgMomenta, Finset.mul_sum, mul_assoc, sub_eq_add_neg]
