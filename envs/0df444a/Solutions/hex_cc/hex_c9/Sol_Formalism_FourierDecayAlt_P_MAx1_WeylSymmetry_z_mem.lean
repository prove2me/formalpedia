-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry.z_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:15:05.65923+00:00
-- url     : https://prove2.me/submissions/c282e5cd-35c8-4f31-a5b4-7e505510d795

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f2.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx1_levelExists
import Theorems.hex_70.hex_e5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_gamma_family_commute_generators
import Theorems.hex_1c.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_ops_G
import Theorems.hex_a5.hex_95.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_mem_Cen
import Theorems.hex_b3.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx2_levelExists
import Theorems.hex_9e.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx8_gamma_family_commute_generators
import Theorems.hex_17.hex_af.Thm_Formalism_FourierDecayAlt_P_Mx8_mem_Cen
import Theorems.hex_43.hex_21.Thm_Formalism_FourierDecayAlt_P_Mx8_ops_G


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
theorem _root_.solution (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (i : Fin P.r) : ∀ y ∈ ({zA P D, zbA P D, ggA P D, ggiA P D, nabA P D, nabsA P D} : Set (A P D)),
    y ∈ Cen P D i := by
  obtain ⟨L, hL⟩ := levelExists P D
  have key := gamma_family_commute_generators L i
  have hG := ops_G P D L hL i
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hgg, hggi, hnab, hnabs, hTT⟩ := hL
  rw [hz, hzb, hgg, hggi, hnab, hnabs] at key
  intro y hy
  rw [mem_Cen]
  exact fun g hg => key g (hG g hg) y hy
end Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
