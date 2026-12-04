-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.setCorr_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:22:17.777649+00:00
-- url     : https://prove2.me/submissions/b22dcfa5-d805-43b4-83bb-5f6b93e826ca

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Theorems.hex_18.hex_3c.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_inS_transport
import Theorems.hex_6b.hex_44.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_fwd
import Theorems.hex_be.hex_07.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_bwd
import Theorems.hex_c0.hex_c6.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_gUH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
theorem _root_.solution : SetCorr := by
  intro r k ε e z zH P hP hPu he hzW hzP _hT u
  have hE : e = fun a => P *ᵥ SetCorrespondence.stdX k r a := funext fun a => (he a).symm
  subst hE
  subst hzP
  have hu : (Formalism.MainNotions.S.uMat u)ᴴ * Formalism.REAL.Jm ε * Formalism.MainNotions.S.uMat u = Formalism.REAL.Jm ε := u.2
  show Formalism.L2.SG.HidaSetting.InS _ _ (Formalism.MainNotions.S.uMat u) ↔ _
  rw [SetCorrespondence.inS_transport P hPu zH (Formalism.MainNotions.S.uMat u)]
  exact ⟨SetCorrespondence.fwd _ zH (SetCorrespondence.gUH P hPu hP (Formalism.MainNotions.S.uMat u) hu) hzW, SetCorrespondence.bwd _ zH hzW⟩
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
