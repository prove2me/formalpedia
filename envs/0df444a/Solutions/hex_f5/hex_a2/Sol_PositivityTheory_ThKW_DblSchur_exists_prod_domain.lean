-- Prove2me | solution 1 for PositivityTheory.ThKW.DblSchur.exists_prod_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:10:27.916808+00:00
-- url     : https://prove2.me/submissions/866dbc15-e5c5-4598-956d-835f6b678d1a

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_4b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaHeisenbergCommutingThetaOperator
import Definitions.hex_24.hex_f6.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SymplOHFNegNeg
import Definitions.hex_9e.hex_09.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilDatumDoubleSpaceActsUnitScalarSeesawCM
import Theorems.hex_87.hex_f4.Thm_PositivityTheory_ThKW_DblSchur_continuous_glue
import Theorems.hex_32.hex_da.Thm_PositivityTheory_ThKW_DblSchur_top_rat
import Theorems.hex_eb.hex_29.Thm_PositivityTheory_ThKW_DblSchur_bot_rat
import Theorems.hex_71.hex_46.Thm_PositivityTheory_ThKW_DblSchur_glue_rat
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_T_rationalMatrices_discrete_cocompact_adelicMatrixSpace
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_e6.hex_e3.Thm_GlobalTheory_meanSquare_addFundamentalDomain_of_cocompact
import Theorems.hex_d6.hex_1a.Thm_PositivityTheory_ThKW_Dbl_botR_add
import Theorems.hex_5e.hex_c7.Thm_PositivityTheory_ThKW_Dbl_continuous_botR
import Theorems.hex_fd.hex_5a.Thm_PositivityTheory_ThKW_Dbl_continuous_topR
import Theorems.hex_65.hex_8b.Thm_PositivityTheory_ThKW_Dbl_topR_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix ComplexConjugate Pointwise
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.DblSchur
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.DblTargetDelta PositivityTheory.ThKW.Dbl GlobalTheory.ThetaSchurF
open GlobalTheory.WeilSchrodinger.DblTargetF (dblG)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {nS nT : ℕ}
variable (F E nS nT)
namespace PositivityTheory.ThKW.DblSchur
theorem _root_.solution : ∃ (μ : Measure (WOF F E nS nT)) (𝓕 : Set (WOF F E nS nT))
    (μ₂ : Measure (WOF F E nS (nT + nT))) (𝓕₂ : Set (WOF F E nS (nT + nT))),
    μ.IsAddHaarMeasure ∧ IsAddFundamentalDomain (ratLF F E nS nT) 𝓕 μ ∧
    μ₂.IsAddHaarMeasure ∧ IsAddFundamentalDomain (ratLF F E nS (nT + nT)) 𝓕₂ μ₂ ∧
    ∀ φ χ : WOF F E nS nT → ℂ, ∫ x in 𝓕₂, φ (topR x) * χ (botR x) ∂μ₂ = (∫ x in 𝓕, φ x ∂μ) * ∫ x in 𝓕, χ x ∂μ := by
  obtain ⟨i1, i2, i3, i4, i5, K, hK, hKc⟩ := GlobalTheory.T.rationalMatrices_discrete_cocompact_adelicMatrixSpace F E nS nT
  obtain ⟨j1, j2, j3, j4, j5, -⟩ := GlobalTheory.T.rationalMatrices_discrete_cocompact_adelicMatrixSpace F E nS (nT + nT)
  have : BorelSpace (WOF F E nS nT) := ⟨rfl⟩
  have : BorelSpace (WOF F E nS (nT + nT)) := ⟨rfl⟩
  obtain ⟨μ, 𝓕, hμ, h𝓕, -⟩ :=
    (GlobalTheory.meanSquare_addFundamentalDomain_of_cocompact (WOF F E nS nT) (ratLF F E nS nT) K hK hKc).1
  have hc' : Continuous (glueE F E nS nT).symm := continuous_topR.prodMk continuous_botR
  let eh : (WOF F E nS nT × WOF F E nS nT) ≃ₜ WOF F E nS (nT + nT) :=
    { (glueE F E nS nT).toEquiv with continuous_toFun := continuous_glue, continuous_invFun := hc' }
  let em := eh.toMeasurableEquiv
  have mp : MeasurePreserving em.symm ((μ.prod μ).map em) (μ.prod μ) :=
    (⟨em.measurable, rfl⟩ : MeasurePreserving em (μ.prod μ) ((μ.prod μ).map em)).symm em
  have qt : Measure.QuasiMeasurePreserving topR ((μ.prod μ).map em) μ :=
    Measure.quasiMeasurePreserving_fst.comp mp.quasiMeasurePreserving
  have qb : Measure.QuasiMeasurePreserving botR ((μ.prod μ).map em) μ :=
    Measure.quasiMeasurePreserving_snd.comp mp.quasiMeasurePreserving
  refine ⟨μ, 𝓕, (μ.prod μ).map em, topR ⁻¹' 𝓕 ∩ botR ⁻¹' 𝓕, hμ, h𝓕,
    (glueE F E nS nT).isAddHaarMeasure_map (μ.prod μ) continuous_glue hc', ⟨?_, ?_, ?_⟩, fun φ χ => ?_⟩
  · exact (h𝓕.nullMeasurableSet.preimage qt).inter (h𝓕.nullMeasurableSet.preimage qb)
  · filter_upwards [qt.ae h𝓕.ae_covers, qb.ae h𝓕.ae_covers] with x ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨⟨glue a.1 b.1, glue_rat a.2 b.2⟩, ?_, ?_⟩
    · show topR (glue a.1 b.1 + x) ∈ 𝓕
      rw [topR_add, top_glue]; exact ha
    · show botR (glue a.1 b.1 + x) ∈ 𝓕
      rw [botR_add, bot_glue]; exact hb
  · intro g g' hne
    let a : ratLF F E nS nT := ⟨topR g.1, top_rat g.2⟩
    let a' : ratLF F E nS nT := ⟨topR g'.1, top_rat g'.2⟩
    let b : ratLF F E nS nT := ⟨botR g.1, bot_rat g.2⟩
    let b' : ratLF F E nS nT := ⟨botR g'.1, bot_rat g'.2⟩
    by_cases h1 : a = a'
    · have h2 : b ≠ b' := fun h2 => hne (Subtype.ext (tb_ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)))
      refine measure_mono_null ?_ (qb.preimage_null (h𝓕.aedisjoint h2))
      rintro x ⟨⟨y, hy, e⟩, ⟨y', hy', e'⟩⟩
      exact ⟨⟨botR y, hy.2, by rw [← e]; rfl⟩, ⟨botR y', hy'.2, by rw [← e']; rfl⟩⟩
    · refine measure_mono_null ?_ (qt.preimage_null (h𝓕.aedisjoint h1))
      rintro x ⟨⟨y, hy, e⟩, ⟨y', hy', e'⟩⟩
      exact ⟨⟨topR y, hy.1, by rw [← e]; rfl⟩, ⟨topR y', hy'.1, by rw [← e']; rfl⟩⟩
  · rw [setIntegral_map_equiv, ← setIntegral_prod_mul]
    have e1 : em ⁻¹' (topR ⁻¹' 𝓕 ∩ botR ⁻¹' 𝓕) = 𝓕 ×ˢ 𝓕 := by
      ext p
      show (topR (glue p.1 p.2) ∈ 𝓕 ∧ botR (glue p.1 p.2) ∈ 𝓕) ↔ _
      rw [top_glue, bot_glue]; rfl
    rw [e1]
    congr 1
    funext p
    show φ (topR (glue p.1 p.2)) * χ (botR (glue p.1 p.2)) = _
    rw [top_glue, bot_glue]
end PositivityTheory.ThKW.DblSchur
