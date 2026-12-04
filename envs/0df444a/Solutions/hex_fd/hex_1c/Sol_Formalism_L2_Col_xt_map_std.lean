-- Prove2me | solution 1 for Formalism.L2.Col.xt_map_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:47:38.293614+00:00
-- url     : https://prove2.me/submissions/9cfba9ec-9fc5-47bc-90dc-78189cb4e46e

import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_d8.hex_eb.Def_Formalism_LocalToGlobal_Columns_XtSumSingle
import Theorems.hex_82.hex_83.Thm_Formalism_L2_Col_xt_sum_single
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_24.hex_b8.Thm_Formalism_L2_Col_ciIntAt_sum
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Col
theorem _root_.solution {a b : ℕ} (z : HomE E a b) (hz : ∀ j l, IntAt P (z (Pi.single j 1) l)) {v : Sp E a} (hv : v ∈ stdAt E a P) :
    z v ∈ stdAt E b P := by
  rw [ciMem_stdAt] at hv ⊢
  intro l
  rw [xt_sum_single z v, Finset.sum_apply]
  exact ciIntAt_sum _ _ fun j _ => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact (hv j).mul (hz j l)
end Formalism.L2.Col
