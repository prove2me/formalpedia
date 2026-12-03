-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.dd_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:22:05.383628+00:00
-- url     : https://prove2.me/submissions/23a65d27-3934-4154-b07b-acae6c2ab9b8

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_47.hex_d9.Thm_Formalism_FourierDecayAlt_P_MAx1_mulOp_mul
import Theorems.hex_71.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_vz_ne
import Theorems.hex_a7.hex_e7.Thm_Formalism_FourierDecayAlt_P_MAx1_eci
import Theorems.hex_de.hex_29.Thm_Formalism_FourierDecayAlt_P_MAx1_comm_eu
import Theorems.hex_35.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx1_vz_ne
import Theorems.hex_fd.hex_9c.Thm_Formalism_FourierDecayAlt_P_Mx2_comm_eu
import Theorems.hex_58.hex_80.Thm_Formalism_FourierDecayAlt_P_Mx2_eci
import Theorems.hex_c1.hex_a7.Thm_Formalism_FourierDecayAlt_P_Mx2_mulOp_mul
import Theorems.hex_de.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx2_vz_ne
import Theorems.hex_de.hex_0a.Thm_Formalism_FourierDecayAlt_P_Mx4_comm_eu
import Theorems.hex_f7.hex_b3.Thm_Formalism_FourierDecayAlt_P_Mx4_eci
import Theorems.hex_1b.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx4_mulOp_mul
import Theorems.hex_ca.hex_e7.Thm_Formalism_FourierDecayAlt_P_Mx4_vz_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt Finset Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable {r : ℕ} (D : DAlg r)
variable {D} {TT : ℝ} (hL : D.Laws TT)
include hL
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution : (D.mulOp (D.inv (D.x M.vzb)) * D.ev M.vzb) * (D.mulOp (D.inv (D.x M.vz)) * D.ev M.vz) =
    (D.mulOp (D.inv (D.x M.vz)) * D.ev M.vz) * (D.mulOp (D.inv (D.x M.vzb)) * D.ev M.vzb) := by
  have h1 : D.ev M.vzb (D.inv (D.x M.vz)) = 0 := by rw [eci hL, if_neg vz_ne.symm]
  have h2 : D.ev M.vz (D.inv (D.x M.vzb)) = 0 := by rw [eci hL, if_neg vz_ne]
  have a1 := comm_eu hL M.vzb M.vz _ h1
  have a2 := comm_eu hL M.vz M.vzb _ h2
  calc (D.mulOp (D.inv (D.x M.vzb)) * D.ev M.vzb) * (D.mulOp (D.inv (D.x M.vz)) * D.ev M.vz)
      = D.mulOp (D.inv (D.x M.vzb)) * (D.ev M.vzb * (D.mulOp (D.inv (D.x M.vz)) * D.ev M.vz)) := mul_assoc _ _ _
    _ = D.mulOp (D.inv (D.x M.vzb)) * ((D.mulOp (D.inv (D.x M.vz)) * D.ev M.vz) * D.ev M.vzb) := by rw [a1]
    _ = (D.mulOp (D.inv (D.x M.vzb)) * D.mulOp (D.inv (D.x M.vz))) * (D.ev M.vz * D.ev M.vzb) := by
        simp only [mul_assoc]
    _ = (D.mulOp (D.inv (D.x M.vz)) * D.mulOp (D.inv (D.x M.vzb))) * (D.ev M.vzb * D.ev M.vz) := by
        rw [mulOp_mul, mulOp_mul, mul_comm (D.inv (D.x M.vzb)) (D.inv (D.x M.vz)), hL.comm M.vz M.vzb]
    _ = D.mulOp (D.inv (D.x M.vz)) * ((D.mulOp (D.inv (D.x M.vzb)) * D.ev M.vzb) * D.ev M.vz) := by
        simp only [mul_assoc]
    _ = D.mulOp (D.inv (D.x M.vz)) * (D.ev M.vz * (D.mulOp (D.inv (D.x M.vzb)) * D.ev M.vzb)) := by rw [a2]
    _ = (D.mulOp (D.inv (D.x M.vz)) * D.ev M.vz) * (D.mulOp (D.inv (D.x M.vzb)) * D.ev M.vzb) :=
        (mul_assoc _ _ _).symm
end Formalism.FourierDecayAlt.P.MAx1
