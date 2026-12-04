-- Prove2me | Theorems.hex_25.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutSE_rDSOpRvGrp_of_nice
-- name    : Formalism.FourierDecayAlt.P.CutSE.rDSOpRvGrp_of_nice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:10:33.651572+00:00
-- url     : https://prove2.me/theorems/25d4830e-4fc1-5c8c-a438-2c7ef2b8a540
-- title:
--   Cut SE: r DSOp Rv Grp of nice
-- statement:
--   The Cut SE construction uses the r DSOp Rv Grp of nice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpRGrp.lean#L132-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpRGrp.lean#L132-L172

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_d3.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpRFinal
import Definitions.hex_64.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatPolyOK
import Definitions.hex_e5.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvFinal
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_e1.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpRGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.rDSOpRvGrp_of_nice (hN : RDSNicePoly) : RDSOpRvGrp := by sorry
