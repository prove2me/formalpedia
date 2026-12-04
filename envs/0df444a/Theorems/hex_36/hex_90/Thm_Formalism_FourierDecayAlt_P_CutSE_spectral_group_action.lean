-- Prove2me | Theorems.hex_36.hex_90.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_group_action
-- name    : Formalism.FourierDecayAlt.P.CutSE.spectral_group_action
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:22:36.915225+00:00
-- url     : https://prove2.me/theorems/369072ce-c4fc-5f89-a466-6a6db3a1dea7
-- title:
--   Cut SE: spectral group action
-- statement:
--   The Cut SE construction uses the spectral group action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSAGrp.lean#L204-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSAGrp.lean#L204-L224

import Definitions.hex_97.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpA
import Definitions.hex_51.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDOpFF
import Definitions.hex_53.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellValues
import Definitions.hex_7c.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSAGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutSE.spectral_group_action : RDSAGrp := by sorry
