-- Prove2me | Theorems.hex_01.hex_f1.Thm_SymBreakQGT_lemma_H_7
-- name    : SymBreakQGT.lemma_H_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:39.763954+00:00
-- url     : https://prove2.me/theorems/01f1c844-4ed0-5112-8582-439fd59edfcf
-- title:
--   Lemma H.7 — A + iB ≥ 0 implies A + itB ≥ 0 for |t| ≤ 1
-- statement:
--   **Lemma H.7** (arXiv:2609.11926v3, SM p. 40). Let `A, B ∈ ℝ^{m×m}` with `Aᵀ = A`, `Bᵀ = −B`. If
--   `A + iB ≥ 0` then `A + itB ≥ 0` for all `t ∈ [−1, 1]`.
--
--   Differences from the source:
--   - encoding: real matrices A, B and the complex matrix A + iB → A.map ofReal + i • B.map ofReal; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma H.7, SM p. 40 (PDF 50)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma H.7** (arXiv:2609.11926v3, SM p. 40). Let `A, B ∈ ℝ^{m×m}` with `Aᵀ = A`, `Bᵀ = −B`. If
`A + iB ≥ 0` then `A + itB ≥ 0` for all `t ∈ [−1, 1]`. -/
theorem lemma_H_7 {m : Type*} [Fintype m] (A B : Matrix m m ℝ) (hA : Aᵀ = A) (hB : Bᵀ = -B)
    (h : (A.map (fun x : ℝ => (x : ℂ)) + Complex.I • B.map (fun x : ℝ => (x : ℂ))).PosSemidef) :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, (A.map (fun x : ℝ => (x : ℂ)) + (Complex.I * (t : ℂ)) • B.map (fun x : ℝ => (x : ℂ))).PosSemidef := by sorry

end SymBreakQGT
