-- Prove2me | solution 2 for QEC.Bounds.BPTCommutingProjectorModel.mem_codeSpace_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:40.552728+00:00
-- url     : https://prove2.me/submissions/7a67bbf4-001d-4e69-b6b3-f9441f21aa50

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
theorem solution (M : BPTCommutingProjectorModel L κ) (vector : L.Register) :
    vector ∈ M.codeSpace.carrier ↔ ∀ check, M.projector check vector = vector := by 
  exact Iff.rfl
