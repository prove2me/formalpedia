-- Prove2me | solution 2 for QEC.Bounds.BPTCommutingProjectorModel.regionSubsystem_selected
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:49:36.6398+00:00
-- url     : https://prove2.me/submissions/8ceb0e1f-68ef-441c-909a-003f846267ba

import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_ef.hex_ef.Def_QEC_Bounds_GeometricLocalityTradeoff_Model
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {κ : Type v} [Fintype κ]
theorem solution (M : BPTCommutingProjectorModel L κ)
    (region : Finset L.Site) : (M.regionSubsystem region).selected = region := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
