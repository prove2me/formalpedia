-- Prove2me | Theorems.hex_40.hex_94.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_ring_key
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.ring_key
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:21:01.656588+00:00
-- url     : https://prove2.me/theorems/4094ed57-5d2d-57b2-a997-3de757260f10
-- title:
--   Set Correspondence: ring key
-- statement:
--   The Set Correspondence construction uses the ring key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MulVecMapMem.lean#L138-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MulVecMapMem.lean#L138-L158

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

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.ring_key {R : Type*} [Ring R] (D H g gs S : R) (hDD : D * D = D) (hDH : D * H = H * D)
    (hHg : gs * H * g = H) (hH1 : H * (1 - D) = S * H + H * S) (hSg : S * g * D = 0)
    (hgS : D * gs * S = 0) : (D * gs * D + (1 - D)) * H * (D * g * D + (1 - D)) = H := by sorry
