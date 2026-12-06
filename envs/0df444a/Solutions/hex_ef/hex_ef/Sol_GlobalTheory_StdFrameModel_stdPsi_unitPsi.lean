-- Prove2me | solution 1 for GlobalTheory.StdFrameModel.stdPsi_unitPsi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:34:49.531155+00:00
-- url     : https://prove2.me/submissions/39803cf1-1a39-4d10-811e-024edafaabec

import Mathlib
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Definitions.hex_51.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemStdLatticeIffIntegralCoords
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_StdFrame_OrthFrame_gram_eq
import Theorems.hex_68.hex_25.Thm_GlobalTheory_StdFrameModel_finMat_unitPsi
import Theorems.hex_54.hex_db.Thm_GlobalTheory_StdFrameModel_mem_latHat_iff
import Theorems.hex_db.hex_81.Thm_GlobalTheory_StdFrameModel_mulVec_mem
import Theorems.hex_b7.hex_93.Thm_GlobalTheory_StdFrameModel_single_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.principalLevelFrame GlobalTheory.StdFrame
open scoped TensorProduct Matrix
namespace GlobalTheory.StdFrameModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.StdFrame.instCMHostS
variable {D : D7}
end GlobalTheory.StdFrameModel
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.principalLevelFrame GlobalTheory.StdFrame
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.StdFrameModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.StdFrame.instCMHostS
variable {D : D7}
theorem solution {V : HSp D} (h : OrthFrame V) : StdPsi (hostF_eq D) (unitPsi h.gram_eq) := by
  refine ⟨⟨1, 1, mul_one _, mul_one _, fun κ => ?_⟩, fun κ => ⟨fun hκ => ⟨(unitPsi h.gram_eq).into κ, fun y => ?_, by simp⟩, ?_⟩⟩
  · rw [finMat_unitPsi, Matrix.one_mul, Matrix.mul_one]
  · rw [finMat_unitPsi]
    refine ⟨mulVec_mem h hκ, fun hy => ?_⟩
    have := mulVec_mem h (inv_mem hκ) hy
    erw [Matrix.mulVec_mulVec, ← Matrix.map_mul] at this
    rw [show (κ⁻¹).1.1 * κ.1.1 = 1 from Units.inv_mul κ.1, Matrix.map_one _ (RingHom.map_zero _) (RingHom.map_one _),
      Matrix.one_mulVec] at this
    exact this
  · rintro ⟨-, hk, -⟩ i j
    have := (mem_latHat_iff h _).1 ((hk _).1 (single_mem h j)) i
    rw [finMat_unitPsi, Matrix.mulVec_single_one] at this
    change sw D ((sw D).symm (κ.1.1 i j)) ∈ _ at this
    rwa [RingEquiv.apply_symm_apply] at this
