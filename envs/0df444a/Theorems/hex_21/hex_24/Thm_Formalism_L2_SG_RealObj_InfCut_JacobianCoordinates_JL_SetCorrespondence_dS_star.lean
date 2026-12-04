-- Prove2me | Theorems.hex_21.hex_24.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_dS_star
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.dS_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:20:20.709319+00:00
-- url     : https://prove2.me/theorems/2124700f-5f3d-5ce8-b89e-77868b911411
-- title:
--   Set Correspondence: d S star
-- statement:
--   The Set Correspondence construction uses the d S star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MulVecMapMem.lean#L179-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MulVecMapMem.lean#L179-L179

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

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.dS_star (i : Fin (2 * r + k + 1)) : star (dS k r i) = dS k r i := by sorry
