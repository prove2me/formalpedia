-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.half_turn_step_scalar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:26:36.222424+00:00
-- url     : https://prove2.me/submissions/23505924-049b-4037-a0a8-930c0e69bcd6

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_a9.hex_94.Thm_UnitaryProducts_PaperProof_Spin_evol_involution
public import Theorems.hex_b1.hex_b7.Thm_UnitaryProducts_PaperProof_Spin_half_turn_step
public import Theorems.hex_2a.hex_e3.Thm_UnitaryProducts_PaperProof_Spin_xz_angle_relations
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution (ε : ℝ) :
    step π ε = (-I) • xz (Real.cos ε) (-Real.sin ε) := by
  rw [half_turn_step, evol_involution (xz_angle_relations _).1 (xz_angle_relations _).2]
  simp
end UnitaryProducts.PaperProof.Spin
