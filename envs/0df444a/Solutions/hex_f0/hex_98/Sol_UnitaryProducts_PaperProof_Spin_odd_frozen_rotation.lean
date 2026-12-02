-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.odd_frozen_rotation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:29:20.80946+00:00
-- url     : https://prove2.me/submissions/027c935a-66df-4647-8698-4aa83fc06569

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_a9.hex_94.Thm_UnitaryProducts_PaperProof_Spin_evol_involution
public import Theorems.hex_2a.hex_e3.Thm_UnitaryProducts_PaperProof_Spin_xz_angle_relations
public import Theorems.hex_68.hex_40.Thm_UnitaryProducts_PaperProof_Spin_odd_frozen_rotation_factor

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
theorem _root_.solution (β ζ : ℝ) (k : ℕ) :
    evol (xz (Real.cos β) (-Real.sin β)) (π * (2 * k + 1) / 2 + ζ) =
      (-I) ^ (2 * k + 1) •
        ((Real.cos ζ : ℂ) • xz (Real.cos β) (-Real.sin β) - (I * Real.sin ζ) • 1) := by
  rw [odd_frozen_rotation_factor,
    evol_involution (xz_angle_relations _).1 (xz_angle_relations _).2,
    mul_sub, mul_smul_comm, mul_smul_comm, mul_one, (xz_angle_relations _).2]
end UnitaryProducts.PaperProof.Spin
