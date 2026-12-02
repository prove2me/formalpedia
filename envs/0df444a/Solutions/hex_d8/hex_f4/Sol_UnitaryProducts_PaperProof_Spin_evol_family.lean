-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.evol_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:23:03.143576+00:00
-- url     : https://prove2.me/submissions/dd9ed148-38bd-4a5a-a295-9a6008ea0e78

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_ee.hex_a7.Thm_UnitaryProducts_PaperProof_Spin_evol_axis
public import Theorems.hex_a2.hex_9f.Thm_UnitaryProducts_Prose_localSteps_evol_smul_sharp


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
theorem _root_.solution (ω θ s a : ℝ) :
    evol (family ω θ s) a = evol Z (θ * s / 2) * evol X (a * (ω / 2)) *
      evol Z (-(θ * s / 2)) := by
  rw [family, Prose.localSteps_evol_smul_sharp, evol_axis]
end UnitaryProducts.PaperProof.Spin
