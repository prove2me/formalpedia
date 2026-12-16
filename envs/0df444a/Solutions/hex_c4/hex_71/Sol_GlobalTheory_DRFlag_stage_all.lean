-- Prove2me | solution 1 for GlobalTheory.DRFlag.stage_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:19:10.055984+00:00
-- url     : https://prove2.me/submissions/429bd5db-f6d5-4a8b-b0c1-6722c0e87cde

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntStepZeroStatement
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAtlasRefiningCocycleStatement
import Definitions.hex_fe.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyAdaptedOfIntStepStatement
import Definitions.hex_f8.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedNextStepTypeStatement
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedSubstepClosureStatement
import Definitions.hex_dc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedLinearPullbackStatement
import Definitions.hex_b8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasPullbackPreservesStepStatement
import Definitions.hex_00.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedClosureLocalSystemStatement
import Definitions.hex_f8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfFullIntStepStatement
import Definitions.hex_c0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyClosureOfEmbeddingStatement
import Definitions.hex_de.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedEmbeddingStatement
import Definitions.hex_24.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasModelComparisonStatement
import Definitions.hex_4c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelOfAtlasStatement
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDeRhamFlag
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_DRFlag_stage_zero
import Theorems.hex_43.hex_fb.Thm_GlobalTheory_DRFlag_stage_succ
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_44.hex_8d.Thm_GlobalTheory_KS_PtDual_ev_res
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_PsiAbelian_ev_res
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_0b.hex_fe.Thm_GlobalTheory_SS_WeakNeronEx_spMap_ev
import Theorems.hex_c6.hex_14.Thm_GlobalTheory_SS_WtRat_ev_res
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_SS_WtRat_ev_spMap
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_ZH_TorsFrame_le_preimage_inf
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tau tau_le spMap_ev ev_res ev_spMap le_preimage_inf le_preimage_map le_preimage_mono le_preimage_comp tanPull initSpan mem_initSpan)
open GlobalTheory GlobalTheory.DRFlag
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.DRFlag
theorem _root_.solution (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (Z : Mdl Y i₀)
    (hZ : ∀ σ, Z.ty σ ⊆ Finset.range (Dw.mult σ + 1)) (n : ℕ) :
    ∀ k : (E →+* ℂ) → ℕ, (∀ σ, k σ ≤ Dw.mult σ) → ∑ σ, k σ = n → PiLocalization₂ Z k := by
  classical
  induction n with
  | zero =>
    intro k _ h
    obtain rfl : k = fun _ => 0 := funext fun σ => Finset.sum_eq_zero_iff.1 h σ (Finset.mem_univ _)
    exact stage_zero hp hW Z hZ
  | succ n ih =>
    intro k hk h
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ n.succ_ne_zero : ∑ σ, k σ ≠ 0)
    have e₁ : Function.update k σ (k σ - 1) σ = k σ - 1 := Function.update_self _ _ _
    refine stage_succ hp hW Z (k := Function.update k σ (k σ - 1)) σ (by have := hk σ; omega) (by omega)
      (fun σ' e => (Function.update_of_ne e _ _).symm) (ih _ (fun σ' => ?_) ?_)
    · by_cases e : σ' = σ
      · subst e; have := hk σ'; omega
      · rw [Function.update_of_ne e]; exact hk σ'
    · rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ), Finset.erase_eq] at h
      omega
end GlobalTheory.DRFlag
