-- Prove2me | solution 3 for QEC.Bounds.BPTCommutingProjectorModel.regionErasureChannel_specification
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:40:17.194584+00:00
-- url     : https://prove2.me/submissions/f4921704-7a88-4e12-9674-470fb666abe7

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
    (region : Finset L.Site) :
    M.regionErasureChannel region = (M.regionSubsystem region).erasureChannelFromRegister := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
