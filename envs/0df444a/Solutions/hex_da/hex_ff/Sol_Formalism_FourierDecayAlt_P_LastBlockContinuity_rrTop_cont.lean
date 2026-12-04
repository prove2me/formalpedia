-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LastBlockContinuity.rrTop_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:24:50.639734+00:00
-- url     : https://prove2.me/submissions/3881ebf1-7d61-4ff7-b3db-c8bc235bdc80

import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
import Definitions.hex_3d.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CcCoefMMono
import Definitions.hex_4e.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermPartsCompactSupport
import Definitions.hex_4e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormLevLimit
import Definitions.hex_a5.hex_17.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDefectNonneg
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_23.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCutInside
import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Theorems.hex_55.hex_c6.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_isLocPt_app
import Theorems.hex_b9.hex_c3.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_heads_of_loc
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b7.hex_19.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_hsV_continuousOn
import Theorems.hex_bf.hex_37.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_topOf_continuousOn
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_c9.hex_5b.Thm_Formalism_FourierDecayAlt_P_PBL_rr_zero_of_not
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LastBlockContinuity
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBE NumberField
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.LastBlockContinuity
theorem _root_.solution (P : M.Par) (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (hF : KB.CptCoef p.T.base F)
    (Cb : ℝ) (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (w : List C.Letter) (hw : KB.CutWord P p.l0 w)
    (h h' : C.LPt) (m : ℕ) (hm : 1 ≤ m) (hsz : D.ptSize h + m = P.r + 1) (hsz' : D.ptSize h' + m = P.r + 1) :
    ContinuousOn (fun cc : ℂ × ℂ => p.RR F (P.r + 1) w (h ++ [(m, cc.1)]) (h' ++ [(m, cc.2)]))
      (({0}ᶜ : Set ℂ) ×ˢ ({0}ᶜ : Set ℂ)) := by
  by_cases hh : (∀ b ∈ h, 1 ≤ b.1 ∧ b.2 ≠ 0) ∧ (∀ b ∈ h', 1 ≤ b.1 ∧ b.2 ≠ 0)
  · obtain ⟨hh1, hh2⟩ := hh
    have hform : ∀ cc ∈ (({0}ᶜ : Set ℂ) ×ˢ ({0}ᶜ : Set ℂ)),
        p.RR F (P.r + 1) w (h ++ [(m, cc.1)]) (h' ++ [(m, cc.2)]) =
          (if w = [] then B.hsInner (p.V F (h ++ [(m, cc.1)])) (p.V F (h' ++ [(m, cc.2)]))
            else Top.topOf P p.l0 p.T p.ν' p.m₀ p.Θ p.TP F w (h ++ [(m, cc.1)]) (h' ++ [(m, cc.2)])) := by
      intro cc hcc
      have l1 := isLocPt_app hh1 hm hcc.1 hsz
      have l2 := isLocPt_app hh2 hm hcc.2 hsz'
      unfold KB.Pl.RR D.RRplace
      rw [dif_pos ⟨l1, l2⟩, dif_neg (by omega), if_pos rfl]
      rfl
    by_cases hw0 : w = []
    · refine (hsV_continuousOn P p F hF h h' hh1 hh2 m hm hsz hsz').congr fun cc hcc => ?_
      rw [hform cc hcc, if_pos hw0]
    · refine (topOf_continuousOn P p F hF Cb hCb w hw h h' hh1 hh2 m hm hsz hsz').congr fun cc hcc => ?_
      rw [hform cc hcc, if_neg hw0]
  · refine (continuousOn_const (c := (0 : ℂ))).congr fun cc _ => ?_
    exact PBL.rr_zero_of_not p F _ w _ _ (fun hl => hh ⟨heads_of_loc hl.1, heads_of_loc hl.2⟩)
end Formalism.FourierDecayAlt.P.LastBlockContinuity
