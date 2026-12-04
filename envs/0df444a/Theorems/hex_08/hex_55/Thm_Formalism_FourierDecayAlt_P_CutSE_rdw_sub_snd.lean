-- Prove2me | Theorems.hex_08.hex_55.Thm_Formalism_FourierDecayAlt_P_CutSE_rdw_sub_snd
-- name    : Formalism.FourierDecayAlt.P.CutSE.rdw_sub_snd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:56:46.342482+00:00
-- url     : https://prove2.me/theorems/08559af2-cc77-59d9-972b-38828b664a40
-- title:
--   Cut SE: rdw sub snd
-- statement:
--   The Cut SE construction uses the rdw sub snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDWaveRad.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDWaveRad.lean#L19-L19

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_57.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfWaveQQ
import Definitions.hex_f7.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDWaveRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
open scoped ComplexConjugate
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem Formalism.FourierDecayAlt.P.CutSE.rdw_sub_snd (a b : Pr V) : (a - b).2.unop = a.2.unop - b.2.unop := by sorry
