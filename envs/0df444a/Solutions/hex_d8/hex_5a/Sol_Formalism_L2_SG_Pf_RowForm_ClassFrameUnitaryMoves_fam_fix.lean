-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.fam_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:35:31.403967+00:00
-- url     : https://prove2.me/submissions/a86745ad-f05b-4d91-a1cf-ed4e39017d03

import Mathlib
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
import Theorems.hex_68.hex_6b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_fam_cs
import Theorems.hex_cb.hex_33.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_fam_last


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
theorem _root_.solution {e : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {M : Matrix (Fin n) (Fin n) ℂ}
    (he : ∀ c, M *ᵥ e c = e c) (hz : M *ᵥ z = z) (b : Fin (r + 1)) : M *ᵥ fam e z b = fam e z b := by
  induction b using Fin.lastCases with
  | last => rw [PtRepPf.fam_last, hz]
  | cast c => rw [PtRepPf.fam_cs, he]
end Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
