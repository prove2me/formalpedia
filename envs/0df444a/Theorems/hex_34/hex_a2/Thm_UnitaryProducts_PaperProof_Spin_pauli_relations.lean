-- Prove2me | Theorems.hex_34.hex_a2.Thm_UnitaryProducts_PaperProof_Spin_pauli_relations
-- name    : UnitaryProducts.PaperProof.Spin.pauli_relations
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:37:58.539591+00:00
-- url     : https://prove2.me/theorems/34a2e3ed-5d4e-51d9-9591-565c0d0bb803
-- title:
--   Spin: pauli relations
-- statement:
--   The Pauli matrices are Hermitian involutions.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L32-L39
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L32-L39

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

theorem UnitaryProducts.PaperProof.Spin.pauli_relations :
    X.IsHermitian ∧ Y.IsHermitian ∧ Z.IsHermitian ∧
    X * X = 1 ∧ Y * Y = 1 ∧ Z * Z = 1 ∧
    X * Z + Z * X = 0 ∧ X * Z * X = -Z := by sorry
