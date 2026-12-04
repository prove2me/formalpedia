-- Prove2me | solution 1 for P2M_PositivityTheory_ThKEst_sqSo_of__0db2c2d7d597
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:20:28.890943+00:00
-- url     : https://prove2.me/submissions/547de3ea-4bab-4b2c-bc91-7810d8d3cd7b

import Definitions.hex_d0.hex_df.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SqAllC
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_19.hex_cb.Def_Development_WeilBound_ThetaLifts_FrameEstimates_RankIffRight
import Definitions.hex_7a.hex_38.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThetaSumNeg
import Theorems.hex_2f.hex_07.Thm_PositivityTheory_ThKEst_Qb_smul
import Theorems.hex_a0.hex_17.Thm_PositivityTheory_ThKEst_qb_sum
import Theorems.hex_aa.hex_d7.Thm_PositivityTheory_ThKEst_qb_piece
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ee.hex_a0.Thm_PositivityTheory_ThKEst_W_Good_update
import Theorems.hex_c4.hex_23.Thm_PositivityTheory_ThKEst_W_at_iff
import Theorems.hex_e8.hex_e1.Thm_PositivityTheory_ThKEst_W_ep_mul
import Theorems.hex_55.hex_7b.Thm_PositivityTheory_ThKEst_W_indep_pure
import Theorems.hex_8d.hex_28.Thm_PositivityTheory_ThKEst_W_pf_mem
import Theorems.hex_f9.hex_44.Thm_PositivityTheory_ThKEst_W_pure_eq
import Theorems.hex_d6.hex_2a.Thm_PositivityTheory_ThKEst_W_pure_mem
import Theorems.hex_21.hex_3d.Thm_PositivityTheory_ThKEst_W_pure_update
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEst
theorem _root_.solution (hF : SoFin) (hC : SoCut) (hP : Parity) (hS : CoefSum) (hE : CoefEq) (hB : CoefBd) : SqSo := by
  classical
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hp φ hφ N
  obtain ⟨m, c, χ, hχ, e⟩ := (hF F E σ B n d X W M χX χW om r s r' s' hp).2.2.2 φ hφ
  have key : Qb B om N fun f => ∑ i, c i • GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f (χ i) := qb_sum hp _ fun i => Qb.smul hp (c := c i) <| by
    obtain ⟨k, ξ, e1, hξ⟩ := hC F E σ B n d X W M χX χW om r s r' s' hp _ (hχ i).2.2
    have hstd : ∀ᶠ u in cofinite, χ i u = ThKEst.W.stdF _ u := ((hχ i).2.1.and hp.good.std).mono fun v hv => hv.1.trans hv.2
    have hg : ThKEst.W.Good (χ i) := ⟨(hχ i).1, hstd⟩
    have e2 : (fun f : SInf F (Fin n × Fin d) => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f (χ i)) =
        fun f : SInf F (Fin n × Fin d) => ∑ j, pureA F f (ThKEst.W.pf (Function.update (χ i) B.v₁ (ξ j))) := funext fun f => by
      conv_lhs => rw [← Function.update_eq_self B.v₁ (χ i), ThKEst.W.pure_update (v := B.v₁) f hstd, e1]
      have e3 : ∀ j, pureA F f (ThKEst.W.pf (Function.update (χ i) B.v₁ (ξ j))) =
          tens (evFin F B.v₁) (ξ j) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f (Function.update (χ i) B.v₁ 1)) := fun j =>
        ThKEst.W.pure_update (v := B.v₁) f hstd (ξ j)
      rw [Finset.sum_congr rfl fun j _ => e3 j]
      funext x
      rw [Finset.sum_apply]
      unfold tens
      rw [Finset.sum_apply, Finset.sum_mul]
    rw [e2]
    refine qb_sum hp _ fun j => qb_piece hP hS hE hB hp N (ThKEst.W.pf_mem (hg.update (hξ j).1.1)) fun f μ hμ z hz => ?_
    rw [← ThKEst.W.pure_eq, ThKEst.W.pure_update (v := B.v₁) f hstd]
    refine (hξ j).2 _ ⟨fun x z hz => ?_, ?_⟩ μ hμ z hz
    · have h1 := (ThKEst.W.at_iff (v := B.v₁) z).1 hz
      have h2 : z = fun i => GlobalTheory.EmbChart.atPlace B.v₁ (evFin F B.v₁ (z i)) := funext fun i =>
        (congrFun h1 i).symm.trans (ThKEst.W.ep_mul (v := B.v₁) (z i))
      rw [h2]
      exact ThKEst.W.indep_pure (v := B.v₁) f (χ i) x _
    · rw [← ThKEst.W.pure_update (v := B.v₁) f hstd]
      exact ThKEst.W.pure_mem f (hg.update (hξ j).1.1)
  obtain ⟨-, p, C, h1, h2, h3⟩ := key
  exact ⟨p, C, h1, h2, fun f g h => by rw [e f]; exact h3 f g h⟩
end PositivityTheory.ThKEst
