-- Prove2me | Theorems.hex_45.hex_fd.Thm_YangMills_WilsonTransfer_quadraticForm_nonneg
-- name    : YangMills.WilsonTransfer.quadraticForm_nonneg
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:20:54.077605+00:00
-- url     : https://prove2.me/theorems/45fd99a4-81d8-5f26-be53-15f41e54af44
-- title:
--   Nonnegativity of the normalized transfer quadratic form
-- statement:
--   For $q\ge0$ and $x:\operatorname{Fin}2\to\mathbb R$, the explicit normalized quadratic form $$Q_q(x)=\frac{(x_0+x_1)^2+q(x_0-x_1)^2}{4}$$ is nonnegative.
-- source:
--   Direct development, results/yang-mills-spectral/FiniteTransfer.lean, declaration YangMills.WilsonTransfer.quadraticForm_nonneg, lines 55-61; exact extracted statement/proof spans, scoped source audit, and Lean type-equality verification.

import Definitions.hex_23.hex_eb.Def_NormalizedFiniteTransfer_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.WilsonTransfer

theorem YangMills.WilsonTransfer.quadraticForm_nonneg {q : ℝ} (hq : 0 ≤ q) (x : Fin 2 → ℝ) :
    0 ≤ quadraticForm q x := by sorry
