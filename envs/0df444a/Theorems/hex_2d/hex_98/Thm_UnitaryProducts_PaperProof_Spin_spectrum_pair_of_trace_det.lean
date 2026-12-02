-- Prove2me | Theorems.hex_2d.hex_98.Thm_UnitaryProducts_PaperProof_Spin_spectrum_pair_of_trace_det
-- name    : UnitaryProducts.PaperProof.Spin.spectrum_pair_of_trace_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:49.556152+00:00
-- url     : https://prove2.me/theorems/2d980d30-4a09-5fc0-b29c-d9f39a45bc0a
-- title:
--   Spin: spectrum pair of trace det
-- statement:
--   For a traceless two-dimensional matrix, determinant `-r²` identifies
--   exactly the two eigenvalues, including their coincidence when `r=0`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L144-L152
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L144-L152

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.spectrum_pair_of_trace_det (A : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ)
    (ht : Matrix.trace A = 0) (hd : Matrix.det A = -r ^ 2) :
    spectrum ℂ A = {r, -r} := by sorry
