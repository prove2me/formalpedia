-- Prove2me | solution 3 for QEC.Bounds.BPTCommutingProjectorModel.mem_codeSpace_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:39.951356+00:00
-- url     : https://prove2.me/submissions/50b44907-9881-454d-944b-de1619ea6de8

import Mathlib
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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold vector; try unfold M.codeSpace.carrier; try unfold check; first | tauto | simp_all | grind | aesop)
