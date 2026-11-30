-- Prove2me | solution 1 for N25.Endgame.SpecialUnitPoleDegrees.finrank_eq_sum_poles
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:58:12.708966+00:00
-- url     : https://prove2.me/submissions/23140ec6-8624-4796-931f-6012ea3de1c8

import Mathlib
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Theorems.hex_bf.hex_4a.Thm_N25_Endgame_cusp_reductions_injective_good
import Definitions.hex_b3.hex_34.Def_N25_PointDifference
import Theorems.hex_7a.hex_36.Thm_N25_Endgame_pG25_degree
import Definitions.hex_e1.hex_84.Def_N25_Endgame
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
import Theorems.hex_2d.hex_4e.Thm_N25_Endgame_redPlace25_degree
import Theorems.hex_17.hex_8f.Thm_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import Theorems.hex_09.hex_e0.Thm_ValuationSubring_isAlgClosed_residueField
import Theorems.hex_ea.hex_2c.Thm_ModularCurve_transcendental_jqModC
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_17.hex_78.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
import Theorems.hex_79.hex_b9.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_51.hex_f0.Thm_AlgebraicCurve_constantsAreBase_of_deg_eq_one
import Theorems.hex_db.hex_ab.Thm_ModularCurve_deg_qInftyPlaceBar
import Theorems.hex_3b.hex_f7.Thm_ModularCurve_order_jqModC
import Theorems.hex_5d.hex_81.Thm_AlgebraicCurve_Place_transcendental_of_ord_ne_zero
import Theorems.hex_57.hex_d2.Thm_AlgebraicCurve_Divisor_degree_eq_finrank_adjoin_of_eq_max_neg_ord
import Theorems.hex_dd.hex_a9.Thm_AlgebraicCurve_IsCurveOver_finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType

set_option autoImplicit false

noncomputable section

open AlgebraicCurve N25.Endgame

namespace N25.Endgame

open N25

variable {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) (R : RedDatum25 p)

include hp

namespace SpecialUnitPoleDegrees

/-- A complete list of the orders computes the degree over the simple subfield. -/
theorem _root_.solution
    [IsCurveOver (κ R.A) (FSpecial R.A)] [FiniteDimensional (κ R.A) (LSpace (0 : Divisor (κ R.A) (FSpecial R.A)))]
    (f : (FSpecial R.A)) (hf : Transcendental (κ R.A) f)
    [FiniteDimensional (IntermediateField.adjoin (κ R.A) ({f} : Set (FSpecial R.A))) (FSpecial R.A)]
    (a : Fin 5 → ℤ) (ha : ∀ i, (redPlace25 R (pG25 i)).ord f = a i)
    (hs : ∀ P : (SpecialPlace R.A), (∀ i, P ≠ redPlace25 R (pG25 i)) → P.ord f = 0) :
    (Module.finrank (IntermediateField.adjoin (κ R.A) ({f} : Set (FSpecial R.A))) (FSpecial R.A) : ℤ) =
      ∑ i : Fin 5, max 0 (-a i) := by
  classical
  let D : Divisor (κ R.A) (FSpecial R.A) := ∑ i : Fin 5, Finsupp.single (redPlace25 R (pG25 i)) (max 0 (-a i))
  have hinj : Function.Injective (fun i => redPlace25 R (pG25 i)) :=
    cusp_reductions_injective_good p hp R
  have hD (P : (SpecialPlace R.A)) : D P = max 0 (-P.ord f) := by
    by_cases hP : ∃ i : Fin 5, P = redPlace25 R (pG25 i)
    · obtain ⟨i, rfl⟩ := hP
      simp [D, Finset.sum_apply, Finsupp.single_apply, hinj.eq_iff, eq_comm, ha]
    · have hn (i : Fin 5) : redPlace25 R (pG25 i) ≠ P := by
        intro h
        exact hP ⟨i, h.symm⟩
      have hz : P.ord f = 0 := hs P (fun i h => hP ⟨i, h⟩)
      simp [D, Finset.sum_apply, hn, hz]
  calc
    _ = Divisor.degree D :=
      (Divisor.degree_eq_finrank_adjoin_of_eq_max_neg_ord f hf D hD).symm
    _ = _ := by simp [D, map_sum, Divisor.degree_single, redPlace25_degree, pG25_degree]

end SpecialUnitPoleDegrees

end N25.Endgame
