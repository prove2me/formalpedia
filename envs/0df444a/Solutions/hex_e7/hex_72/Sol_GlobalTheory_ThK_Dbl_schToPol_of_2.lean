-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.schToPol_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:51.242808+00:00
-- url     : https://prove2.me/submissions/0aacaf7f-884b-4d0d-8617-46a56bb2c9b3

import Mathlib
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_89.hex_90.Def_Development_WeilBound_ThetaLifts_LatticeBasics_DenseG
import Definitions.hex_fb.hex_89.Def_Development_WeilBound_ThetaLifts_LatticeBasics_DenseM
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Theorems.hex_41.hex_34.Thm_GlobalTheory_ThK_Dbl_Dense_pol_dense
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_fd.hex_2d.Thm_GlobalTheory_CompanionTheory_AdelicHeis_pure_mem
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_ba.hex_f0.Thm_GlobalTheory_ThK_Dbl_Dense_pf_mem
import Theorems.hex_98.hex_3c.Thm_GlobalTheory_ThK_Dbl_Dense_pure_mem
import Theorems.hex_07.hex_7e.Thm_GlobalTheory_ThK_Dbl_Dense_schA_le
import Theorems.hex_e0.hex_9b.Thm_PositivityTheory_ThKG_I_add
import Theorems.hex_b9.hex_27.Thm_PositivityTheory_ThKG_I_smul
import Theorems.hex_3a.hex_9d.Thm_PositivityTheory_ThKG_I_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (hW : WeilConv) : SchToPol := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hp h0 hz Φ hΦ
  obtain ⟨hc, hcont⟩ := hW F E σ B n d X W M χX χW om r s r' s' hp (Or.inr h0)
  have add := fun Φ Ψ => PositivityTheory.ThKG.I_add (Φ := Φ) (Ψ := Ψ) hp.weil fun Φ h => (hc Φ h).1
  funext h
  have key : ∀ Φ ∈ Submodule.span ℂ {Φ | ∃ f φ, Dense.Good φ ∧ Φ = pure (F := F) (κ := Fin n × Fin d) f φ},
      Φ ∈ schA F _ ∧ M.I om Φ h = 0 := fun Φ hΦ => by
    induction hΦ using Submodule.span_induction with
    | zero => exact ⟨zero_mem _, congrFun (PositivityTheory.ThKG.I_zero M om) h⟩
    | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by rw [add _ _ hx.1 hy.1, hx.2, hy.2, add_zero]⟩
    | smul a x _ hx => exact ⟨Submodule.smul_mem _ _ hx.1, by rw [PositivityTheory.ThKG.I_smul, hx.2, mul_zero]⟩
    | mem x hx =>
      obtain ⟨f, φ, hφ, rfl⟩ := hx
      have hm : ∀ f, pure f φ ∈ schA F _ := fun f => Dense.pure_mem f hφ
      let T : SInf F (Fin n × Fin d) →L[ℂ] ℂ :=
        { toFun := fun f => M.I om (pure f φ) h
          map_add' := fun f g => by
            rw [← add _ _ (hm f) (hm g)]
            exact congrArg (M.I om · h) (funext fun _ => add_mul _ _ _)
          map_smul' := fun c f => by
            rw [RingHom.id_apply, smul_eq_mul, ← PositivityTheory.ThKG.I_smul]
            exact congrArg (M.I om · h) (funext fun _ => mul_assoc _ _ _)
          cont := hcont _ (Dense.pf_mem hφ) h }
      have := Dense.pol_dense M hp.base hp.herm hp.skew T fun g hg => congrFun (hz _ (Submodule.subset_span
        ⟨g, hg, φ, hφ.1, (hφ.2.and hp.good.std).mono fun v hv => hv.1.trans hv.2.symm, rfl⟩)) h
      exact ⟨hm f, DFunLike.congr_fun this f⟩
  exact (key Φ (Dense.schA_le hΦ)).2
end GlobalTheory.ThK.Dbl
