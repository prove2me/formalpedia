-- Prove2me | Theorems.hex_2d.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_pairing_zero_right
-- name    : Formalism.FourierDecayAlt.P.CutSE.spectral_pairing_zero_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:36:32.903908+00:00
-- url     : https://prove2.me/theorems/2df9069a-c8ac-5dd2-a91f-0c3b8f033607
-- title:
--   Cut SE: spectral pairing zero right
-- statement:
--   The Cut SE construction uses the spectral pairing zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPZeroR.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPZeroR.lean#L15-L36

import Definitions.hex_76.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPair
import Definitions.hex_d1.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLQOf
import Definitions.hex_a3.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDGqRes
import Definitions.hex_52.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPZeroR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutSE.spectral_pairing_zero_right : RDSPZeroR := by sorry
