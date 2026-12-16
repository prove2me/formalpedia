-- Prove2me | solution 2 for GlobalTheory.TrueBranch.det_ne_zero_of_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:36:24.679782+00:00
-- url     : https://prove2.me/submissions/a88de7b0-3160-45a7-91cc-5bd08abfefd4

import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_64.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BrEquivAll
import Definitions.hex_d7.hex_32.Def_Formalism_LocalToGlobal_Divisibility_BrJoint
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsBranchingMapEquivariantNonzeroCommon
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TrueBranch
open Formalism.L2.DIV Formalism.L2.Col
variable {ι : Type} [Fintype ι] {N n : ℕ}
theorem _root_.solution {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Matrix.unitaryGroup (Fin n) ℂ) : k.det ≠ 0 := by
  have h := Matrix.det_of_mem_unitary hk
  intro h0
  rw [h0] at h
  have := Unitary.star_mul_self_of_mem h
  simp at this
