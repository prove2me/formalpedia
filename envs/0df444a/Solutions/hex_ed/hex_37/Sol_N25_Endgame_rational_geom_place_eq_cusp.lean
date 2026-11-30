-- Prove2me | solution 1 for N25.Endgame.rational_geom_place_eq_cusp
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:22:13.256208+00:00
-- url     : https://prove2.me/submissions/a7995b3b-2053-41e1-a795-5e56a5e371a4

import Mathlib
import Theorems.hex_36.hex_1d.Thm_N25_Endgame_rational_reduction_eq_cusp_reduction
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_2e.hex_46.Def_N25_UnitLaurentField
import Definitions.hex_85.hex_90.Def_N25_CoefficientMap
import Theorems.hex_61.hex_46.Thm_ModularCurve_qExpFunctionFieldC_eq_adjoin_image_coeffMap_qExpFunctionFieldC
import Theorems.hex_ea.hex_2c.Thm_ModularCurve_transcendental_jqModC
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_17.hex_78.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
import Theorems.hex_79.hex_b9.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_af.hex_36.Thm_AlgebraicCurve_finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
import Theorems.hex_09.hex_e0.Thm_ValuationSubring_isAlgClosed_residueField
import Definitions.hex_19.hex_e6.Def_N25_FiniteBaseFunctionFields
import Definitions.hex_67.hex_f0.Def_N25_CanonicalModularDictionaryGoodCharacteristic
import Definitions.hex_ad.hex_73.Def_AlgebraicCurve_PlaceFieldEquiv
import Definitions.hex_70.hex_66.Def_N25_CanonicalPointPlaces
import Definitions.hex_20.hex_8f.Def_N25_CanonicalNormalizedPoints
import Definitions.hex_06.hex_2a.Def_N25_NormalizedPointPivot
import Definitions.hex_0d.hex_28.Def_N25_ExplicitBinaryFieldSemantics
import Definitions.hex_4d.hex_07.Def_N25_ExplicitSmallThreeSemantic
import Definitions.hex_0b.hex_1f.Def_N25_ExplicitF16Field
import Definitions.hex_a1.hex_da.Def_N25_NormalizedPointPredicates
import Definitions.hex_e8.hex_ff.Def_N25_CanonicalThreeNormalization
import Definitions.hex_40.hex_77.Def_N25_ExplicitSmallThreeFields
import Definitions.hex_0f.hex_10.Def_N25_ExplicitKummerThreeProjective
import Definitions.hex_d3.hex_c8.Def_N25_ExplicitWeilThreeLinear
import Definitions.hex_0c.hex_68.Def_N25_ExplicitKummerThreeF81
import Definitions.hex_b3.hex_34.Def_N25_PointDifference
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_9f.hex_2a.Def_N25_UnitSeries
import Definitions.hex_df.hex_67.Def_ModularCurve_LaurentCoeff
import Theorems.hex_9f.hex_bf.Thm_ModularCurve_ord_qInftyPlaceBar
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Definitions.hex_c1.hex_33.Def_N25
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Theorems.hex_09.hex_6b.Thm_ModularCurve_isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField
import Theorems.hex_2a.hex_4e.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_laurentBaseChange
import Theorems.hex_35.hex_92.Thm_AlgebraicCurve_Place_exists_comap_algebraMap_eq_of_constantFieldExtension
import Definitions.hex_24.hex_b0.Def_ModularCurve_ComplexPlaceDictionaryOf
import Theorems.hex_ba.hex_43.Thm_ModularCurve_jqModC_mem_intFormRatiosC
import Theorems.hex_b7.hex_6d.Thm_ModularCurve_exists_ringHom_place_order_eq_mul_ord_of_qExpansion_slash
import Theorems.hex_27.hex_02.Thm_ModularCurve_ord_eq_neg_width_of_order_eq_mul_ord_of_qExpansion_slash
import Theorems.hex_d1.hex_03.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index
import Theorems.hex_8a.hex_b9.Thm_ModularCurve_exists_tendsto_realizeOf_mul_exp_of_not_mem_toValuationSubring
import Definitions.hex_83.hex_3e.Def_N25_UnitAnalytic
import Definitions.hex_33.hex_e4.Def_ModularCurve_SiegelFunction
import Theorems.hex_08.hex_8c.Thm_ModularCurve_qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit
import Theorems.hex_18.hex_9c.Thm_ModularCurve_realizeOf_eq_div
import Theorems.hex_8e.hex_86.Thm_ModularCurve_exists_complexPlaceDictionaryOf
import Theorems.hex_fe.hex_bd.Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_pt_eq_of_mem
import Theorems.hex_b0.hex_8a.Thm_N25_Endgame_pointDiff_eq_zero_iff_generic25
import Theorems.hex_10.hex_14.Thm_ModularCurve_natCard_fibres_jqModC_eq_natCard_doubleCoset_of_finrank_eq_index
import Theorems.hex_f1.hex_65.Thm_ModularCurve_two_mul_genusFF_add_card_fibres_eq_finrank_add_two_of_gamma1_le
import Theorems.hex_7d.hex_93.Thm_AlgebraicCurve_genus_eq_zero_of_isPrincipal_single_sub_single
import Theorems.hex_84.hex_37.Thm_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver
import Theorems.hex_2e.hex_b1.Thm_AlgebraicCurve_dCoordGenerates_of_isCurveOver
import Theorems.hex_e4.hex_50.Thm_AlgebraicCurve_functionFieldRiemannRoch_of_isAlgClosed_of_transcendental
import Theorems.hex_d7.hex_f1.Thm_AlgebraicCurve_constantsAreBase_of_isAlgClosed_of_transcendental
import Theorems.hex_35.hex_ea.Thm_AlgebraicCurve_genus_eq_genusFF
import Theorems.hex_78.hex_65.Thm_AlgebraicCurve_stichtenothGenusExists_of_isCurveOver
import Theorems.hex_d4.hex_f0.Thm_AlgebraicCurve_weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists
import Theorems.hex_2d.hex_4e.Thm_N25_Endgame_red_pointDiff25
import Theorems.hex_17.hex_8f.Thm_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import Definitions.hex_d8.hex_2d.Def_N25_CuspReduction
import Theorems.hex_36.hex_33.Thm_N25_Endgame_pG25_rational
import Theorems.hex_29.hex_a0.Thm_N25_Endgame_pointDiff_mem_M
import Theorems.hex_dc.hex_48.Thm_ValuationSubring_exists_isFrobeniusAt_of_liesOverPrime
import Theorems.hex_b7.hex_6d.Thm_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Theorems.hex_e1.hex_ff.Thm_ModularCurve_qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental
import Theorems.hex_51.hex_f0.Thm_AlgebraicCurve_constantsAreBase_of_deg_eq_one
import Theorems.hex_db.hex_ab.Thm_ModularCurve_deg_qInftyPlaceBar
import Theorems.hex_3b.hex_f7.Thm_ModularCurve_order_jqModC
import Theorems.hex_bd.hex_d3.Thm_ModularCurve_genusFF_gammaH_residueField_eq_of_not_dvd
import Theorems.hex_64.hex_b5.Thm_N25_Endgame_coe_redM25
import Definitions.hex_f8.hex_5c.Def_N25_ReductionMap

set_option autoImplicit false

namespace N25.Endgame

/-- Injectivity of reduction on rational divisor classes lifts cusp exhaustion. -/
theorem _root_.solution
    (D₂ : RedDatum25 2)
    (hinj : Function.Injective (redM25 (by decide) D₂))
    (P : GPlace) (hP : IsRationalGeomPlace P) :
    ∃ i : Fin 5, P = pG25 i := by
  obtain ⟨i, hi⟩ := rational_reduction_eq_cusp_reduction D₂ P hP
  have hQ := pG25_rational i
  let z : ↥N25.M := ⟨pointDiff P (pG25 i) (hP.1.trans hQ.1.symm),
    pointDiff_mem_M P (pG25 i) hP hQ⟩
  have hzred : red25 D₂ z = 0 := by
    change red25 D₂ (pointDiff P (pG25 i) (hP.1.trans hQ.1.symm)) = 0
    rw [red_pointDiff25]
    unfold pointDiff
    change AlgebraicCurve.Pic0.mk _ = AlgebraicCurve.Pic0.mk 0
    apply congrArg AlgebraicCurve.Pic0.mk
    apply Subtype.ext
    change Finsupp.single (redPlace25 D₂ P) (1 : ℤ) -
      Finsupp.single (redPlace25 D₂ (pG25 i)) 1 = 0
    rw [hi, sub_self]
  have hzmap : redM25 (by decide) D₂ z = redM25 (by decide) D₂ 0 := by
    apply Subtype.ext
    rw [coe_redM25, coe_redM25]
    simpa only [ZeroMemClass.coe_zero, map_zero] using hzred
  have hz : pointDiff P (pG25 i) (hP.1.trans hQ.1.symm) = 0 :=
    congrArg Subtype.val (hinj hzmap)
  exact ⟨i, (pointDiff_eq_zero_iff_generic25 P (pG25 i) hP.1 hQ.1).mp hz⟩

end N25.Endgame
