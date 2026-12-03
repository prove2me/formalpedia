-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.commute_m0_Ul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:21:32.728366+00:00
-- url     : https://prove2.me/submissions/b7985672-8f84-4434-8427-2e9a02d0c114

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_8c.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_fn_comm
import Theorems.hex_15.hex_7d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_raising_constant_eq_shift
import Theorems.hex_06.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_sc
import Theorems.hex_ef.hex_6d.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_nabs
import Theorems.hex_d2.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_nabla_star_commute_gamma_inv
import Theorems.hex_cb.hex_4d.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absTerm
import Theorems.hex_80.hex_46.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_fn_comm
import Theorems.hex_2d.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_raising_constant_eq_shift
import Theorems.hex_fe.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_sc_Ul
import Theorems.hex_c7.hex_98.Thm_Formalism_FourierDecayAlt_P_Fr5_fn_comm
import Theorems.hex_3a.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_comm
import Theorems.hex_d1.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx5_fn_comm
import Theorems.hex_3f.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx6_raising_constant_eq_shift
import Theorems.hex_6e.hex_4f.Thm_Formalism_FourierDecayAlt_P_Mx7_absTerm
import Theorems.hex_57.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx7_fn_comm
import Theorems.hex_a9.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_nabs
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_89.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx7_nabla_star_commute_gamma_inv
import Theorems.hex_e7.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx7_raising_constant_eq_shift
import Theorems.hex_d8.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx7_sc_Ul
import Theorems.hex_4a.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_sc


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D7
open  Formalism.FourierDecayAlt Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (hSc : SSScalar) (hN : NabSS) (hLNs : LevNabs) (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (u : ℂ) :
    Commute (m0A P D u) (ggiA P D * Ul P D u) := by
  obtain ⟨_, _, _, _, _, nsGi, _⟩ := hLNs P D
  have cGiz : Commute (ggiA P D) (zA P D) := fn_comm P D _ _ _ _
  have h1 : Commute (nabsA P D) (ggiA P D * Ul P D u) := by
    unfold Ul; rw [Finset.mul_sum]
    exact Commute.sum_right _ _ _ (fun j hj => absTerm _ _ _ _ (kap_comm_nabs P D _).symm
      (nabla_star_commute_gamma_inv _ _ _ _ nsGi (hN P D j hj).2 cGiz.eq) (kap_comm_sc P D _ _).symm)
  have h2 : Commute (zA P D * ggiA P D) (ggiA P D * Ul P D u) :=
    (cGiz.symm.mul_right (sc_Ul hSc P D _ _)).mul_left ((Commute.refl _).mul_right (sc_Ul hSc P D _ _))
  rw [raising_constant_eq_shift]; exact (h1.neg_left).sub_left (h2.smul_left _)
end Formalism.FourierDecayAlt.P.MAx1.D7
