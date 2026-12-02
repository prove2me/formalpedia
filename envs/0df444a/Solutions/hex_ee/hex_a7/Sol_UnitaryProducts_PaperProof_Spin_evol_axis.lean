-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.evol_axis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:22:05.336903+00:00
-- url     : https://prove2.me/submissions/aee0dbd9-14ec-4386-a911-c2a9f7a136ad

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_34.hex_a2.Thm_UnitaryProducts_PaperProof_Spin_pauli_relations
public import Theorems.hex_a9.hex_94.Thm_UnitaryProducts_PaperProof_Spin_evol_involution
public import Theorems.hex_8a.hex_88.Thm_UnitaryProducts_PaperProof_Spin_pauli_conj
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (φ a : ℝ) :
    evol (axis φ) a = evol Z (φ / 2) * evol X a * evol Z (-(φ / 2)) := by
  have hcancel : evol Z (φ / 2) * evol Z (-(φ / 2)) = 1 := by
    rw [← evol_add, add_neg_cancel, evol_zero]
  rw [evol_involution (axis_relations φ).1 (axis_relations φ).2,
    evol_involution pauli_relations.1 pauli_relations.2.2.2.1]
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    hcancel, mul_smul_comm, smul_mul_assoc, pauli_conj]
end UnitaryProducts.PaperProof.Spin
