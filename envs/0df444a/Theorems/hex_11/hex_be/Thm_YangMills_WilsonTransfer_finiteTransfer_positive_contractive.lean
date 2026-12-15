-- Prove2me | Theorems.hex_11.hex_be.Thm_YangMills_WilsonTransfer_finiteTransfer_positive_contractive
-- name    : YangMills.WilsonTransfer.finiteTransfer_positive_contractive
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:24:07.794919+00:00
-- url     : https://prove2.me/theorems/11be8ab4-65d6-5bf1-bb1f-3d10fb1018e7
-- title:
--   Positivity and normalized contraction of the transfer form at tanh K
-- statement:
--   For $K\ge0$ and the two-coordinate real vector $x$, the normalized form at $q=\tanh K$ satisfies $0\le Q_{\tanh K}(x)\le(x_0^2+x_1^2)/2$. This is the concrete finite contraction, not a non-Abelian Wilson transfer theorem.
-- source:
--   Direct development, results/yang-mills-spectral/FiniteTransfer.lean, declaration YangMills.WilsonTransfer.finiteTransfer_positive_contractive, lines 78-84; exact extracted statement/proof spans, scoped source audit, and Lean type-equality verification.

import Definitions.hex_23.hex_eb.Def_NormalizedFiniteTransfer_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.WilsonTransfer

theorem YangMills.WilsonTransfer.finiteTransfer_positive_contractive {K : ℝ} (hK : 0 ≤ K) (x : Fin 2 → ℝ) :
    0 ≤ quadraticForm (Real.tanh K) x ∧
      quadraticForm (Real.tanh K) x ≤ (x 0^2 + x 1^2) / 2 := by sorry
