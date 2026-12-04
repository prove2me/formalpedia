-- Prove2me | Theorems.hex_18.hex_3c.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_inS_transport
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.inS_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:06.743383+00:00
-- url     : https://prove2.me/theorems/183ceefe-f518-58ec-9b8c-0e368f809499
-- title:
--   Set Correspondence: in S transport
-- statement:
--   The Set Correspondence construction uses the in S transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MulVecMapMem.lean#L88-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MulVecMapMem.lean#L88-L106

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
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
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
variable {k r : ℕ}

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.inS_transport (P : Mk k r) (hP : IsUnit P.det) (zH : Vk k r) (U : Mk k r) :
    Formalism.L2.SG.HidaSetting.InS (fun a => P *ᵥ stdX k r a) (P *ᵥ zH) U ↔ InSstd (P⁻¹ * U * P) zH := by sorry
