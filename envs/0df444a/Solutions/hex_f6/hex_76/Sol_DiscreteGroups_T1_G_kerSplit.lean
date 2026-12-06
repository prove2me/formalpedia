-- Prove2me | solution 1 for DiscreteGroups.T1.G.kerSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:30:46.49507+00:00
-- url     : https://prove2.me/submissions/a6c6c3da-91fb-421c-9b61-37f9bf68c7ae

import Definitions.hex_a8.hex_2b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UncutHalf
import Definitions.hex_51.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_KerSplitLIntSub
import Theorems.hex_f0.hex_b3.Thm_DiscreteGroups_T1_G_kerSplit_lInt_sub
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_b4.hex_ea.Thm_PositivityTheory_Rg_BcB_Desc_Comp_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.E1
open scoped Classical
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
namespace DiscreteGroups.T1.G
theorem _root_.solution : KerSplit := by
  intro E _ _ _ n D π ι _ k₁ k₂ τ C N hb U _ _
  set S := piSp D π ι with hS
  set W := U ∘L Sᗮ.subtypeL with hW
  refine ⟨U ∘L S.starProjection, ⟨fun f hf => ?_, fun f hf => ?_⟩, ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.2 hf]
  · rw [ContinuousLinearMap.comp_apply, (Submodule.starProjection_apply_eq_zero_iff S).2 hf, map_zero]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) fun f => ?_
    calc ‖(U ∘L S.starProjection) f‖ = ‖U (S.starProjection f)‖ := rfl
      _ ≤ ‖U‖ * ‖S.starProjection f‖ := U.le_opNorm _
      _ ≤ ‖U‖ * ‖f‖ := mul_le_mul_of_nonneg_left (S.norm_starProjection_apply_le f) (norm_nonneg U)
  · set V := U - U ∘L S.starProjection with hV
    have hWU : ‖W‖ ≤ ‖U‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) fun f => ?_
      exact U.le_opNorm (f : Hs (ι := ι) D)
    have hVW : ‖V‖ ≤ ‖W‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W) fun f => ?_
      have h1 : V f = W ⟨Sᗮ.starProjection f, Sᗮ.starProjection_apply_mem f⟩ := by
        change U f - U (S.starProjection f) = U (Sᗮ.starProjection f)
        rw [Submodule.starProjection_orthogonal_val, map_sub]
      rw [h1]
      refine (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg W))
      exact Sᗮ.norm_starProjection_apply_le f
    have hint : ∫ x, lInt D k₁ k₂ τ U x ∂D.ν - ∫ x, lInt D k₁ k₂ τ (U ∘L S.starProjection) x ∂D.ν =
        ∫ x, lInt D k₁ k₂ τ V x ∂D.ν := by
      rw [← integral_sub (hb U).1 (hb _).1]
      congr 1
      funext x
      rw [hV, kerSplit_lInt_sub]
    rw [hint]
    have hc := (hb V).2
    have hU0 : 0 ≤ C * (1 + τ) ^ N * ‖U‖ := (norm_nonneg _).trans (hb U).2
    rcases le_or_gt 0 (C * (1 + τ) ^ N) with hc0 | hc0
    · exact hc.trans (mul_le_mul_of_nonneg_left hVW hc0)
    · have hUz : ‖U‖ = 0 := le_antisymm
        (not_lt.1 fun h => absurd hU0 (not_le.2 (mul_neg_of_neg_of_pos hc0 h))) (norm_nonneg U)
      have hWz : ‖W‖ = 0 := le_antisymm (hWU.trans hUz.le) (norm_nonneg W)
      have hVz : ‖V‖ = 0 := le_antisymm (hVW.trans hWz.le) (norm_nonneg V)
      rw [hWz, mul_zero]
      rw [hVz, mul_zero] at hc
      exact hc
end DiscreteGroups.T1.G
