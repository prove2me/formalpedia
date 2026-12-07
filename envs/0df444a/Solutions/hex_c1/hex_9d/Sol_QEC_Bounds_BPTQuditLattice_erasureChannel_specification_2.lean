-- Prove2me | solution 2 for QEC.Bounds.BPTQuditLattice.erasureChannel_specification
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:16:46.91994+00:00
-- url     : https://prove2.me/submissions/9e550783-43e4-4043-a594-382f64dd5c56

import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_ef.hex_ef.Def_QEC_Bounds_GeometricLocalityTradeoff_Model
import Theorems.hex_f4.hex_0e.Thm_QEC_Semantics_QuditSubsystem_erasureChannel_specification

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators
universe u v
open QEC.Bounds.BPTQuditLattice
theorem solution (L : BPTQuditLattice) (region : Finset L.Site) :
    L.erasureChannel region = (L.subsystem region).erasureChannelFromRegister := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
