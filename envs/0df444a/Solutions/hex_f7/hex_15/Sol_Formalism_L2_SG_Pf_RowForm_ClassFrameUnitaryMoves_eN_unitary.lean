-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.eN_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:11.956501+00:00
-- url     : https://prove2.me/submissions/51eb0e6c-26d3-4ae4-ad4f-c67e775d6c04

import Mathlib
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
import Theorems.hex_36.hex_d8.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_dot_self_

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
variable {n r k : ℕ}
variable {ε : Fin n → Bool}
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
theorem _root_.solution (U : Matrix (Fin k) (Fin k) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin k) ℂ) (y : Fin k → ℂ) :
    eN (U *ᵥ y) = eN y := by
  have hUU : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').1 hU
  have h : ((∑ i, ‖(U *ᵥ y) i‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
    rw [dot_self_, dot_self_, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← Matrix.star_eq_conjTranspose, hUU,
      vecMul_one]
  unfold eN
  rw [Complex.ofReal_injective h]
end Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
