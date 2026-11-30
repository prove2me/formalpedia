-- Prove2me | Theorems.hex_22.hex_40.Thm_Formalism_FourierDecayAlt_P_CutMP_inverse_beta_minus_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.inverse_beta_minus_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:48.944128+00:00
-- url     : https://prove2.me/theorems/2240c837-43ff-5a4a-91d4-1a0902478f81
-- title:
--   Cut MP: inverse beta minus holds
-- statement:
--   The Cut MP construction uses the inverse beta minus holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L273-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L273-L287

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix InvEig

theorem Formalism.FourierDecayAlt.P.CutMP.inverse_beta_minus_holds : RInvBetaM := by sorry
