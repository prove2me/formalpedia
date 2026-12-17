-- Prove2me | solution 1 for GlobalTheory.HalfGeo.charSt_of_specSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:41:05.296858+00:00
-- url     : https://prove2.me/submissions/c6d3564f-20c6-45c8-9f9e-956103e1bd1d

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_eb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointExtensionSplit
import Definitions.hex_c3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionSectionPullback
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterOfSpectralResult
import Theorems.hex_d3.hex_cb.Thm_GlobalTheory_HalfGeo_tors_sect_of_local
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_HTMap_Val_map
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a6.hex_03.Thm_GlobalTheory_HtChar_ker_pow
import Theorems.hex_39.hex_89.Thm_GlobalTheory_HtChar_root_mem
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_78.hex_79.Thm_GlobalTheory_grpPullback_lift_torsion
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HalfGeo
open GlobalTheory.HTMap GlobalTheory.HtChar
namespace GlobalTheory.HalfGeo
theorem _root_.solution : SpecSt → CharSt := by
  intro hSpec
  intro E _ _ _ H Dw l Xo c O _ β Z _ K _ _ ξ₀ ξ hξ q hq hζK hs R _ _ _ _ _ _ x hx R' _ r u x₀ hu hur hx₀ hux₀
    p _ ψ ψ' z yy _ hψ' hz hyy s s' s'' hs't hss' hs'' χ ch hW hI
  subst hx hux₀ hz hyy
  intro w a hw ha
  obtain ⟨σ, hσ, hwσ⟩ := tors_sect_of_local hq x hs ψ w hw

  let k : TorsK Z.t (spMap (algebraMap R K) ≫ x) q :=
    ⟨pull (spMap (algebraMap R K)) rfl σ, MonoidHom.mem_ker.2 (by
      rw [powMonoidHom_apply, ← map_pow, hσ, map_one])⟩
  have hk : k.1.left = spMap (algebraMap R K) ≫ σ.left := rfl
  have hkq : ((χ k : Kˣ) : K) ^ q = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ker_pow, map_one, Units.val_one]
  obtain ⟨a₀, ha₀⟩ := root_mem (R := R) hq hkq
  have ha₀q : a₀ ^ q = 1 := IsFractionRing.injective R K (by rw [map_pow, ha₀, hkq, map_one])
  have hval : (ch.χ _ w : ↥(intO ℂ_[p])) = ψ a₀ := hI σ k a₀ w hσ hk hwσ ha₀
  let r₀ : Rˣ := (IsUnit.of_pow_eq_one ha₀q hq).unit
  have hr₀ : (r₀ : R) = a₀ := rfl

  have hw₁ : (spMap r ≫ σ.left) ≫ Z.t.G.hom = x₀ ≫ Z.j := by
    rw [Category.assoc, over_w σ, hx₀]
  let w₁ : Over.mk ((Over.mk x₀).hom ≫ Z.j) ⟶ Z.t.G := mkPt (spMap r ≫ σ.left) hw₁
  have hw₁q : w₁ ^ q = 1 := tors_of (g := spMap r) (w := σ) rfl hσ
  obtain ⟨σ', hσ'φ, hσ't⟩ := GlobalTheory.grpPullback_lift_torsion _ _ Z.oF.t.G Z.t.G _ Z.m.cm.F Z.m.cart (Over.mk x₀) w₁
  have hσ'q : σ' ^ q = 1 := hσ't q hw₁q
  have hσ'φ' : σ'.left ≫ Z.m.φ = spMap r ≫ σ.left := hσ'φ

  let aK : Over.mk (spMap u ≫ x₀) ⟶ Z.oF.t.G := pull (spMap u) rfl σ'
  have haK : aK.left ≫ Z.m.φ = k.1.left := by
    show (spMap u ≫ σ'.left) ≫ Z.m.φ = _
    rw [Category.assoc, hσ'φ', spc_assoc, hur, hk]
  have hWK := hW k aK haK
  let r₁ : R'ˣ := Units.map r.toMonoidHom r₀
  have hr₁K : Units.map u.toMonoidHom r₁ = χ k := by
    ext
    show u (r a₀) = _
    rw [← RingHom.comp_apply, hur, ha₀]
  rw [← hr₁K] at hWK

  have haσ' : a.left = spMap ψ' ≫ σ'.left := by
    refine Z.m.cart.1.hom_ext ?_ ?_
    · change a.left ≫ Z.m.φ = (spMap ψ' ≫ σ'.left) ≫ Z.m.φ
      rw [ha, Category.assoc, hσ'φ', hwσ, spc_assoc, spc_assoc, hψ']
    · rw [Over.w a, Category.assoc, Over.w σ']
      rfl
  have hC := hSpec E H Dw l Xo c O β Z R' K ℂ_[p] u ψ' hu x₀ (spMap u ≫ x₀) (spMap ψ' ≫ x₀) q hq σ' s' aK s a s''
    hσ'q hs't rfl hss' haσ' hs'' r₁ hWK
  have hfin : Units.map ψ'.toMonoidHom r₁ = Units.map (intO ℂ_[p]).subtype.toMonoidHom (ch.χ _ w) := by
    ext
    show ψ' (r a₀) = ((ch.χ _ w : ↥(intO ℂ_[p])) : ℂ_[p])
    rw [hval, ← RingHom.comp_apply, hψ']
    rfl
  rw [← hfin]
  exact hC
end GlobalTheory.HalfGeo
