-- Prove2me | solution 1 for Formalism.L2.Col.ookPsiSuppX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:46:01.410032+00:00
-- url     : https://prove2.me/submissions/de3d2dd5-8d47-4c4e-b555-df7c7cb5297b

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_Columns_ChainOneOkL
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Theorems.hex_96.hex_9e.Thm_Formalism_L2_Col_ookOmPhi_eq
import Theorems.hex_2d.hex_77.Thm_Formalism_L2_Col_ookLast
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_6d.hex_72.Thm_Formalism_L2_Col_ocbPhi_fPos_lt
import Theorems.hex_bb.hex_4a.Thm_Formalism_L2_Col_ocbS_intAt_natCast
import Theorems.hex_6c.hex_f7.Thm_Formalism_L2_Col_ookEntB_joinX
import Theorems.hex_cd.hex_04.Thm_Formalism_L2_Col_phiGS_eq
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Col
theorem _root_.solution (c : LocCst X (rowSG Pr sel mu)) (hs : c.sharp = true) {m2 : ℕ} (hm : R.m = m2 + 2) (P : rowSG Pr sel mu)
    (hP : P.1 ∈ Pr.vGs) (x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' : Sp X.E (R.N (m2 + 1)))
    (h : PsiAt Ch sel mu c m2 P 1 x₀ y' ≠ 0) (s : Fin (R.N m2)) (l : Fin (R.N (m2 + 1))) :
    IntAt P.1 ((qOf P.1 : X.E) ^ c.A * x₀ (Pi.single s 1) l) := by
  classical
  obtain ⟨hc', hc, hk, -, ha, -⟩ := ookLast (R := R) hm
  unfold PsiAt at h
  rw [ookOmPhi_eq Ch sel mu c hs m2 P hP] at h
  have h' := right_ne_zero_of_mul h
  rw [phiGS_eq] at h'
  have hC := (ite_ne_right_iff.1 h').1
  have hp' : LocE.fPos R.k (cOf R m2) (R.N m2) s.1 < R.r + (m2 + 1 - 1) * R.t := by
    rw [ha]; exact ocbPhi_fPos_lt hk (Nat.lt_of_lt_of_le s.2 (Nat.le_add_right _ _))
  have h1 := hC.1 l.1 _ (Nat.lt_of_lt_of_le l.2 (Nat.le_add_right _ _)) hp'
  rw [ookEntB_joinX (qOf P.1) hc' hc hk x₀ y' l.2 s.2] at h1
  refine IntAt.mul ?_ h1
  rw [← Nat.cast_pow]
  exact ocbS_intAt_natCast _
end Formalism.L2.Col
