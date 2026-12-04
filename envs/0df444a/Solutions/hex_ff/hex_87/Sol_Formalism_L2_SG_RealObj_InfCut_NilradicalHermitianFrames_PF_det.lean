-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.PF_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:19:32.57803+00:00
-- url     : https://prove2.me/submissions/36a397c7-1ed6-4b1c-b8b2-0c02d0d44093

import Mathlib
import Definitions.hex_43.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_VolumeZeroFintype
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_0b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MPFConjTranspose
import Theorems.hex_f8.hex_61.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_PF_mul
import Theorems.hex_5f.hex_65.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_PF_sum
import Theorems.hex_58.hex_42.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_PF_prod
import Theorems.hex_17.hex_85.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_PF_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
variable {ι : Type*}
variable {α β γ : Type*}
namespace Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
theorem _root_.solution [Fintype α] [DecidableEq α] {M : (ι → ℝ) → Matrix α α ℂ} (hM : MPF M) :
    (fun y => (M y).det) ∈ PF ι := by
  have h : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [h]
  exact PF_sum _ fun σ _ => PF_mul (PF_const _) (PF_prod _ fun i _ => hM _ _)
end Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
