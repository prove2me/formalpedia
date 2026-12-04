-- Prove2me | Theorems.hex_34.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutSE_rDRadIdOfSpec_of_grpId_theta
-- name    : Formalism.FourierDecayAlt.P.CutSE.rDRadIdOfSpec_of_grpId_theta
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:48:58.677544+00:00
-- url     : https://prove2.me/theorems/34f36db6-ee66-51db-bda8-651793f34383
-- title:
--   Cut SE: r DRad Id Of Spec of grp Id theta
-- statement:
--   The Cut SE construction uses the r DRad Id Of Spec of grp Id theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialIdentityOfQuadratic.lean#L299-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialIdentityOfQuadratic.lean#L299-L328

import Definitions.hex_0b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentOfAB
import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.rDRadIdOfSpec_of_grpId_theta (hG : RDGrpIdOfSpec) (hT : Formalism.FourierDecayAlt.P.CutMP.JA.LT.ThetaJ) (hN : RDJNice)
    (hW : RDWaveJ) (hL : RDOpLocal) : RDRadIdOfSpec := by sorry
