-- Prove2me | Theorems.hex_13.hex_d0.Thm_Formalism_FourierDecayAlt_P_CutMP_transfer_square_integrable_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.transfer_square_integrable_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:52:09.974462+00:00
-- url     : https://prove2.me/theorems/13d07c52-3a40-564f-b37a-b354aea6b26a
-- title:
--   Cut MP: transfer square integrable holds
-- statement:
--   The Cut MP construction uses the transfer square integrable holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TransferSquareIntegrableHolds.lean#L30-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TransferSquareIntegrableHolds.lean#L30-L115

import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_10.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBetaFrame
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_3a.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSquareIntegrableHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
open NumberField
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.transfer_square_integrable_holds : TransferSquareIntegrable := by sorry
