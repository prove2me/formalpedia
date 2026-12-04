-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.sitesOKM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:45:49.131312+00:00
-- url     : https://prove2.me/submissions/08ea257a-a9d9-461b-8685-7c0eadaf7dce

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_57.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_isSiteA
import Theorems.hex_e5.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_sitesCommuteA
import Theorems.hex_df.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_start_ent
import Theorems.hex_53.hex_99.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_commutes_of_ent
import Theorems.hex_da.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_mem_sitesFrom
import Theorems.hex_af.hex_b5.Thm_Formalism_FourierDecayAlt_P_Mx8_commutes_of_ent
import Theorems.hex_ba.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx8_isSiteA
import Theorems.hex_a4.hex_16.Thm_Formalism_FourierDecayAlt_P_Mx8_mem_sitesFrom
import Theorems.hex_31.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx8_sitesCommuteA
import Theorems.hex_19.hex_8b.Thm_Formalism_FourierDecayAlt_P_Mx8_start_ent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt Matrix Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.YangianSpanCharacter.T
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution : SitesOKM := by
  intro P D _ l
  refine ⟨fun σ hσ => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := WeylSymmetry.mem_sitesFrom P D 0 σ hσ
    exact ⟨WeylSymmetry.isSiteA P D j, WeylSymmetry.commutes_of_ent P D j _ (WeylSymmetry.start_ent P D l j)⟩
  · unfold sitesFromD
    rw [List.drop_zero, List.pairwise_reverse, List.pairwise_ofFn]
    intro i j hij
    exact WeylSymmetry.sitesCommuteA P D j i (ne_of_gt hij)
end Formalism.FourierDecayAlt.P.MAx1
