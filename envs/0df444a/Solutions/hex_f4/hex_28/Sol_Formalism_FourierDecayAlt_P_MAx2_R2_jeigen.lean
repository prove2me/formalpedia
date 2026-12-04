-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.jeigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:21:17.850263+00:00
-- url     : https://prove2.me/submissions/9fb150ba-58cd-48ff-ade1-497e2a62212c

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_66.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_z_ne
import Theorems.hex_b1.hex_5c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zi
import Theorems.hex_72.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zbi
import Theorems.hex_6c.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_ggi
import Theorems.hex_bd.hex_4d.Thm_P2M_Formalism_FourierDecayAlt_P_MAx2_R2_gg_ne__02afaf7b6aa0
import Theorems.hex_e8.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_thb_ggi
import Theorems.hex_e0.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_mul
import Theorems.hex_34.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_add
import Theorems.hex_c7.hex_d4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_sub
import Theorems.hex_be.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_neg
import Theorems.hex_ed.hex_a1.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_alg
import Theorems.hex_cd.hex_ca.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_kap
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_bf.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_nab_act
import Theorems.hex_4b.hex_1e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_nabs_act
import Theorems.hex_5f.hex_76.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_z_act
import Theorems.hex_68.hex_19.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_zb_act
import Theorems.hex_28.hex_92.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_gg_act
import Theorems.hex_50.hex_2e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ggi_act
import Theorems.hex_46.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_th_jf
import Theorems.hex_a2.hex_f7.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_thb_jf
import Theorems.hex_3c.hex_7f.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_cmValueConst_eq
import Theorems.hex_38.hex_f9.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_wC_eq
import Theorems.hex_09.hex_ae.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_wC_eq
import Theorems.hex_5c.hex_da.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_wC_eq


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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution (b d : ℕ) : JEigen (Pb b) (fun _ => jf b (d + 1 + 2 * b)) (lamb b d) := by
  intro Y
  funext π
  have hτ := hT b
  have hx : ∀ Y π, M.xC (Pb b) π Y = 1 := fun Y π => by simp [M.xC]
  have h21 : weightedSumBis (Pb b) (DQ (Pb b)) Y = 0 := by simp [weightedSumBis]
  have h12 : S12 (Pb b) (DQ (Pb b)) Y = 0 := by simp [S12]
  have h4 : S4 (Pb b) (DQ (Pb b)) Y = 0 := by simp [S4]
  have hp : (∏ s, ((Y : ℂ) + lamb b d s)) = (Y - 1 / 2) * (Y - 1 / 2 - d) := by
    rw [show (∏ s, ((Y : ℂ) + lamb b d s)) = ∏ s : Fin 2, ((Y : ℂ) + lamb b d s) from rfl, Fin.prod_univ_two]
    simp [lamb]; ring
  rw [cmValueConst_eq, t11, h21, h12, h4, mul_zero, mul_zero, zero_mul, add_zero, add_zero, add_zero, hp]
  simp only [xA, l0A, m0A, act_mul, act_add, act_sub, act_neg, act_alg, act_kap, gg_act, ggi_act, nab_act, nabs_act,
    z_act, zb_act, hx, wC_eq, one_smul]
  simp only [map_sub, map_neg, map_add, map_smul, thb_mul, th_jf hτ, thb_jf hτ, theta_bar_zeta, thb_zb, thb_zi hτ, thb_ggi hτ]
  refine S_ext fun q => ?_
  have h1 := gg_ne' q
  have h2 := z_ne hτ q
  have h3 : conj q.1.2 ≠ 0 := (map_ne_zero _).2 h2
  have h4 : (((Pb b).TT : ℝ) : ℂ) = 1 := by simp [M.Par.TT]
  simp only [ev_mul, ev_sub, ev_add, ev_neg, ev_smul, ev_zero, ev_gg, ev_ggi hτ, eval_zeta, ev_zb, ev_zi hτ, ev_zbi hτ, h4] at *
  generalize ev (jf b (d + 1 + 2 * b)) q = J
  generalize conj q.1.2 = w at *
  generalize q.1.2 = x at *
  push_cast
  field_simp
  ring
end Formalism.FourierDecayAlt.P.MAx2.R2
