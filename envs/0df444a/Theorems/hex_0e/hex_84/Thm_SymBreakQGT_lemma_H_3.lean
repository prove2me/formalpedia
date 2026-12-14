-- Prove2me | Theorems.hex_0e.hex_84.Thm_SymBreakQGT_lemma_H_3
-- name    : SymBreakQGT.lemma_H_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:06.708922+00:00
-- url     : https://prove2.me/theorems/0e846baf-3015-5806-bbd3-45c30e45a29e
-- title:
--   Lemma H.3 — M ≥ YNY† ⇔ N⁻¹ ≥ Y†M⁻¹Y for positive-definite M, N
-- statement:
--   **Lemma H.3** (arXiv:2609.11926v3, SM p. 37). Let `M`, `N` be positive-definite Hermitian matrices
--   of sizes `m × m` and `n × n`. For `Y ∈ ℂ^{m×n}`: `M ≥ Y N Y†` iff `N⁻¹ ≥ Y† M⁻¹ Y`.
--
--   Differences from the source:
--   - encoding: matrices of sizes m × m, n × n → matrices indexed by finite types; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma H.3, SM p. 37 (PDF 47)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma H.3** (arXiv:2609.11926v3, SM p. 37). Let `M`, `N` be positive-definite Hermitian matrices
of sizes `m × m` and `n × n`. For `Y ∈ ℂ^{m×n}`: `M ≥ Y N Y†` iff `N⁻¹ ≥ Y† M⁻¹ Y`. -/
theorem lemma_H_3 {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m m ℂ) (N : Matrix n n ℂ) (hM : M.PosDef) (hN : N.PosDef) (Y : Matrix m n ℂ) :
    (M - Y * N * Yᴴ).PosSemidef ↔ (N⁻¹ - Yᴴ * M⁻¹ * Y).PosSemidef := by sorry

end SymBreakQGT
