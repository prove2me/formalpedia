-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.k_ops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:30:51.219831+00:00
-- url     : https://prove2.me/submissions/c317c7c1-92ee-4074-828c-096ab27ad788

import Definitions.hex_d9.hex_50.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceLine
import Definitions.hex_ac.hex_0d.Def_Development_WeilBound_ThetaLifts_FrameEstimates_GrpTop
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
import Theorems.hex_33.hex_5f.Thm_P2M_PositivityTheory_ThKG_Loc_Bump_pureA_mem__7ed22eba64cd
import Theorems.hex_01.hex_62.Thm_PositivityTheory_ThKG_Loc_Bump_exists_admissible_functional_adelic
import Theorems.hex_54.hex_38.Thm_PositivityTheory_ThKG_Loc_Bump_mem_kAt
import Theorems.hex_b3.hex_23.Thm_PositivityTheory_ThKG_Loc_Bump_kAt_cpt
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_a8.hex_1b.Thm_PositivityTheory_ThKG_Loc_Bump_equicont
import Theorems.hex_82.hex_95.Thm_PositivityTheory_ThKG_Loc_Bump_strong_of_weak
import Theorems.hex_7f.hex_a4.Thm_PositivityTheory_ThKG_Loc_Bump_vac_fin
import Theorems.hex_eb.hex_bb.Thm_PositivityTheory_ThKG_Loc_Bump_weak_bounded
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKCT PositivityTheory.ThKF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
variable {M : Model σ X W} {M₁ : Model σ X₁ W₁} {H : Plane E n n₁} {H' : Plane E d d₁} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁}
  {u : (AE F E)ˣ → Matrix (Fin n) (Fin d) (AE F E)} {ei ev}
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (hS : StabEx) (hO : ArchOp) {K : Subgroup (UA σ X.J)} (hK : IsStab B K) {χX χW om r s r' s'}
    (hP : IsPair B M χX χW om r s r' s') : ∃ T : kAt K (evI F) → SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n × Fin d),
      (∀ k, IsArchOp om (k.1, 1) (T k)) ∧ (∀ k, ∀ f ∈ M.Pol B.ψ B.emb, T k f ∈ M.Pol B.ψ B.emb) ∧ (∀ f, Continuous fun k => T k f) ∧
      ∀ q : Seminorm ℂ (SInf F (Fin n × Fin d)), Continuous q → ∃ p : Seminorm ℂ (SInf F (Fin n × Fin d)), Continuous p ∧
        ∀ k f, q (T k f) ≤ p f := by
  have h1 : (1 : UA σ W.J) ∈ UAt σ W (evI F) := (atGrp σ W (evI F)).one_mem
  choose T hT hPol using fun k : kAt K (evI F) => hO F E σ B n d X W M χX χW om r s r' s' hP k.1 (mem_kAt.1 k.2).2 1 h1
  haveI : CompactSpace (kAt K (evI F)) := isCompact_iff_compactSpace.1 (kAt_cpt hS hP.base hP.herm hK)
  obtain ⟨g₀, hg, ⟨a, ha⟩, -⟩ := vac_fin hP.good
  have hw : ∀ f (l : SInf F (Fin n × Fin d) →L[ℂ] ℂ), Continuous fun k => l (T k f) := fun f l => by
    obtain ⟨l', hl, hl'⟩ := exists_admissible_functional_adelic ((g₀ a)⁻¹ • l) a
    have hc := (IsUWeilPair.isUSplitting hP.weil).cont l' hl _ (pureA_mem' f hg)
    refine (hc.comp (continuous_subtype_val.prodMk (continuous_const (y := (1 : UA σ W.J))))).congr fun k => ?_
    have := (hT k).1 f g₀ hg
    exact (congrArg l' this).trans (by
      rw [hl' _ _ hg]
      exact mul_inv_cancel_left₀ ha _)
  have hb : ∀ f (q : Seminorm ℂ (SInf F (Fin n × Fin d))), Continuous q → ∃ C, ∀ k, q (T k f) ≤ C := fun f q hq =>
    weak_bounded (fun k => T k f) (fun l => by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hw f l).continuousOn
      exact ⟨C, fun k => hC k trivial⟩) q hq
  refine ⟨T, hT, fun k => hPol k ⟨(mem_kAt.1 k.2).2, ((hK _).1 (mem_kAt.1 k.2).1).1⟩ ⟨h1, fun w => ?_⟩,
    fun f => strong_of_weak _ (hw f) (hb f), fun q hq => equicont T q hq fun f => hb f q hq⟩
  rw [mat_one', Matrix.map_one _ (map_zero _) (map_one _)]
  exact Commute.one_left _
end PositivityTheory.ThKG.Loc.Bump
