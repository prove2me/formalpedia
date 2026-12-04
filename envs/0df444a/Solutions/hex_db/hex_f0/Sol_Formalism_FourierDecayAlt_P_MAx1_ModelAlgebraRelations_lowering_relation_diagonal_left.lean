-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.lowering_relation_diagonal_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:13:08.371849+00:00
-- url     : https://prove2.me/submissions/db7f8d51-afa3-4bd4-af59-5ab5671bfe98

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_69.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_sc
import Theorems.hex_66.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_sc
import Theorems.hex_82.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lA_eq
import Theorems.hex_98.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_commutator_identity_one
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_ed.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lowering_constant_eq_shift
import Theorems.hex_6e.hex_3c.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Lam_sc
import Theorems.hex_d4.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_gG__d437b8
import Theorems.hex_d4.hex_59.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Gg
import Theorems.hex_73.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_N_g__736831
import Theorems.hex_64.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_cc_g
import Theorems.hex_ab.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_x_N
import Theorems.hex_e3.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_cc
import Theorems.hex_ac.hex_6d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_half
import Theorems.hex_15.hex_b8.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_sc
import Theorems.hex_2b.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx6_Gg__2bb78f
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1
import Theorems.hex_a1.hex_a0.Thm_Formalism_FourierDecayAlt_P_Mx6_Lam_sc
import Theorems.hex_c1.hex_7b.Thm_Formalism_FourierDecayAlt_P_Mx6_N_g__c17bb9
import Theorems.hex_5e.hex_e8.Thm_Formalism_FourierDecayAlt_P_Mx6_cc_g
import Theorems.hex_36.hex_09.Thm_Formalism_FourierDecayAlt_P_Mx6_commutator_identity_one
import Theorems.hex_98.hex_2a.Thm_Formalism_FourierDecayAlt_P_Mx6_gG
import Theorems.hex_61.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx6_half
import Theorems.hex_fc.hex_0b.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_cc
import Theorems.hex_0a.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_sc
import Theorems.hex_c3.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx6_lA_eq
import Theorems.hex_98.hex_6b.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_constant_eq_shift
import Theorems.hex_24.hex_66.Thm_Formalism_FourierDecayAlt_P_Mx6_x_N
import Theorems.hex_fb.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx7_lA_eq
import Theorems.hex_b0.hex_f3.Thm_Formalism_FourierDecayAlt_P_Mx7_lowering_constant_eq_shift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
theorem _root_.solution (u v : ℂ) (hu : Good P u) (hv : Good P v) :
    (u - v) • (t22 P D u * lA P D v - lA P D v * t22 P D u) = -(t22 P D u * (lA P D u - lA P D v)) := by
  have h := commutator_identity_one (nabA P D) (cc P D) (ggA P D) (ggiA P D) (xA P D u) (abelian₂ P D u) (abelian₂ P D v) (u + 1 / 2) (v + 1 / 2)
    (N_g P D) (x_N P D u) (gG P D) (Gg P D) (cc_g P D) (kap_sc P D _ _) (kap_sc P D _ _) (kap_cc P D _)
    (Lam_sc P D _ _) (Lam_sc P D _ _) (by rw [half]; exact L3.Lam1 P D u v hu hv)
  rw [half] at h
  rw [t22, lA_eq, lA_eq, lowering_constant_eq_shift, lowering_constant_eq_shift]
  exact h
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
