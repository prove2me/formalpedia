-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.off_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:40:20.72525+00:00
-- url     : https://prove2.me/submissions/3741c761-1b0d-4156-960b-0f2574cf2c7a

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_26.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_mul
import Theorems.hex_54.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_xEx_up
import Theorems.hex_36.hex_50.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_ss
import Theorems.hex_7a.hex_c2.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_sss
import Theorems.hex_dc.hex_a3.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_xEx_insert
import Theorems.hex_a4.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_fac_ne
import Theorems.hex_44.hex_b0.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_rho_up_ne
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_4b.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_fac_ne
import Theorems.hex_43.hex_1c.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_mul
import Theorems.hex_52.hex_58.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_ss
import Theorems.hex_11.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_sss
import Theorems.hex_f7.hex_09.Thm_Formalism_FourierDecayAlt_P_Mx5_rho_up_ne
import Theorems.hex_36.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx5_xEx_insert
import Theorems.hex_d6.hex_d2.Thm_Formalism_FourierDecayAlt_P_Mx5_xEx_up
import Theorems.hex_fb.hex_7f.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_mul
import Theorems.hex_f4.hex_7c.Thm_Formalism_FourierDecayAlt_P_Mx6_xEx_up
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_a8.hex_df.Thm_Formalism_FourierDecayAlt_P_Mx7_fac_ne
import Theorems.hex_a1.hex_14.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_mul
import Theorems.hex_c9.hex_7b.Thm_Formalism_FourierDecayAlt_P_Mx7_xEx_up


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D5
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.D5
theorem _root_.solution (Y : ℂ) (hx : ∀ π, xC P π Y ≠ 0) {l j : ℕ}
    (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l) :
    (kap P D fun π => xEx P {l} π Y) * star (SS P D l) * ((kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) * SS P D j) =
      star (SS P D l) * SS P D j * kap P D fun π => xEx P {l, j} π Y := by
  have h1 : star (SS P D l) * (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) =
      (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) * star (SS P D l) :=
    (kap_sss P D l _ fun π π' h => by rw [rho_up_ne P hj hjl h]).eq.symm
  have h2 : (kap P D fun π => xEx P {l} π Y) * (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) =
      kap P D fun π => xEx P {l, j} π Y := by
    rw [← kap_mul]
    congr 1; funext π
    rw [xEx_insert P {l} j (by simp [mem_sdiff, hjl]; simpa using hj), Finset.pair_comm j l,
      mul_comm (Y + (rho P π j : ℂ)), mul_assoc, mul_inv_cancel₀ (fac_ne P (hx π) hj), mul_one]
  calc (kap P D fun π => xEx P {l} π Y) * star (SS P D l) * ((kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) * SS P D j)
      = (kap P D fun π => xEx P {l} π Y) * (star (SS P D l) * (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹)) * SS P D j := by
        simp only [mul_assoc]
    _ = (kap P D fun π => xEx P {l} π Y) * (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) *
          (star (SS P D l) * SS P D j) := by rw [h1]; simp only [mul_assoc]
    _ = _ := by
        rw [h2]
        exact ((kap_sss P D l _ (xEx_up P l _ (by simp) _)).mul_right
          (kap_ss P D j _ (xEx_up P j _ (by simp) _))).eq
end Formalism.FourierDecayAlt.P.MAx1.D5
