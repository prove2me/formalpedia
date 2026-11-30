-- Prove2me | solution 1 for N25.fricke_closed_cusp_degree_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:57:59.828091+00:00
-- url     : https://prove2.me/submissions/ba15a85b-1113-4ac6-b672-a2a825160e02

import Mathlib
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_ec.hex_76.Def_AlgebraicCurve_ConstantFieldPullback
import Theorems.hex_18.hex_a2.Thm_AlgebraicCurve_Place_not_mem_iff_ord_neg
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Theorems.hex_50.hex_07.Thm_N25_fricke_cusp_five_orbit
import Definitions.hex_97.hex_84.Def_N25_LocalKummerCharacter
import Definitions.hex_c1.hex_33.Def_N25
import Theorems.hex_3f.hex_ed.Thm_ModularCurve_diamondAutHBar_mul_and_diamondAutHBar_one
import Theorems.hex_59.hex_bd.Thm_ValuationSubring_exists_mem_inertiaSubgroupIn_cyclotomicCharacter_eq
import Theorems.hex_b1.hex_46.Thm_ValuationSubring_exists_mem_inertiaSubgroupIn_padicIntegers_localGaloisToGlobal_eq
import Theorems.hex_98.hex_11.Thm_ExtCitation_cycloChar_primeLocalToGlobal_eq_one_of_mem_inertia
import Theorems.hex_31.hex_3b.Thm_ExtCitation_exists_isFrobeniusAt_apply_primeLocalToGlobal
import Theorems.hex_6c.hex_3e.Thm_ValuationSubring_cycloChar_eq_unitOfCoprime_of_isFrobeniusAt
import Theorems.hex_a5.hex_a0.Thm_ExtCitation_liesOverPrime_primeLocalPlace
import Theorems.hex_08.hex_38.Thm_ModularCurve_diamondAutHBar_eq_refl_of_mem_or_neg_mem
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_7e.hex_38.Thm_ModularCurve_modularFunctionFieldFullC_le_qExpFunctionFieldC_gamma0
import Theorems.hex_fe.hex_66.Thm_ModularCurve_exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_gammaH_of_charZero
import Theorems.hex_2f.hex_1b.Thm_ModularCurve_diamondAutHBar_apply_coeffEmb_eq_coeffEmb_ringAut_apply
import Theorems.hex_9f.hex_bf.Thm_ModularCurve_ord_qInftyPlaceBar
import Theorems.hex_3b.hex_f7.Thm_ModularCurve_order_jqModC
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Theorems.hex_08.hex_a0.Thm_ModularCurve_transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
import Theorems.hex_d1.hex_03.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index
import Theorems.hex_10.hex_14.Thm_ModularCurve_natCard_fibres_jqModC_eq_natCard_doubleCoset_of_finrank_eq_index
import Theorems.hex_cf.hex_8e.Thm_AlgebraicCurve_exists_finset_sum_neg_ord_eq_finrank_of_isAlgClosed
import Theorems.hex_6d.hex_a4.Thm_ModularCurve_heckeDiamondInputsHAll
import Theorems.hex_0d.hex_c5.Thm_ModularCurve_exists_algEquiv_xHFunctionFieldBar_slash_fricke_and_galois_smul
import Theorems.hex_1f.hex_4c.Thm_ModularCurve_coe_apply_eq_qExpand_jqModC_of_forall_coeffMap_mul_qExpansion_slash_fricke_eq
import Theorems.hex_b9.hex_46.Thm_N25_cusp_galois_contraction
import Definitions.hex_c3.hex_f0.Def_ModularCurve_ArithmeticGalois
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Theorems.hex_46.hex_c3.Thm_N25_Endgame_cusp_constant_fibre_degree25
import Theorems.hex_e8.hex_4e.Thm_N25_Endgame_rational_geometric_constant_extension25
import Definitions.hex_74.hex_45.Def_ModularCurve_GeometricBaseChange
import Theorems.hex_c4.hex_ba.Thm_N25_Endgame_rational_algebraic_constants25
import Theorems.hex_f0.hex_dd.Thm_AlgebraicCurve_Place_ord_eq_zero_of_isAlgebraic
import Definitions.hex_83.hex_3e.Def_N25_UnitAnalytic
import Theorems.hex_e1.hex_e4.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_qExpFunctionFieldC
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_09.hex_6b.Thm_ModularCurve_isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField
import Theorems.hex_70.hex_42.Thm_AlgebraicCurve_Place_sum_deg_fiberConstants_eq_deg_of_isCurveOver
import Theorems.hex_cb.hex_00.Thm_AlgebraicCurve_Place_ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open ModularCurve AlgebraicCurve

open scoped MatrixGroups Pointwise

namespace N25

open Endgame

/-- The transitive five-point Fricke orbit lies over a closed cusp of degree
at least five, whose normalized j-pole order is twenty-five. -/
theorem _root_.solution (ι : Qbar →+* ℂ) (W : GL (Fin 2) ℝ)
    (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (25 : ℝ), 0]) :
    ∃ Q : QPlace, IsCusp j25 Q ∧ Q.ord j25 = -25 ∧ 5 ≤ Q.deg := by
  classical
  let : Algebra FQ FG := emb25.toRingHom.toAlgebra
  have he := rational_geometric_constant_extension25
  let : IsScalarTower ℚ FQ FG := he.1
  let : Algebra.IsIntegral FQ FG := he.2.1
  let : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨w, hw, hi, _, _, ht⟩ := fricke_cusp_five_orbit ι W hW
  let V (i : Fin 5) : GPlace := SemilinearAut.ofAlgAut w.symm • pG25 i
  let Q : QPlace := Place.restrictConstants FQ (V 0)
  have hc (i : Fin 5) :
      (V i).toValuationSubring.comap emb25.toRingHom = Q.toValuationSubring := by
    obtain ⟨σ, hσ⟩ := ht.1 0 i
    have h := cusp_galois_contraction σ (V 0)
    change arithmeticGalois FQ σ • V 0 = V i at hσ
    rw [hσ] at h
    exact h
  have horder : Q.ord j25 = -25 := by
    have ho := Place.ord_restrictConstants (K := ℚ) (V 0) j25
    have hr := Place.ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension
      (K := ℚ) (K' := Qbar) (F := FQ) (F' := FG)
      he.2.2 rational_algebraic_constants25 (V 0)
    simp only [hr, Nat.cast_one, one_mul] at ho
    exact ho.symm.trans (hw 0)
  refine ⟨Q, ?_, horder, ?_⟩
  · exact (Place.not_mem_iff_ord_neg Q j25).mpr (by rw [horder]; norm_num)
  · let f : Fin 5 → {P : GPlace |
        P.toValuationSubring.comap emb25.toRingHom = Q.toValuationSubring} :=
      fun i => ⟨V i, hc i⟩
    have hf : Function.Injective f := fun i j h => hi (congrArg Subtype.val h)
    have hdegree := cusp_constant_fibre_degree25 Q
    let : Finite {P : GPlace |
        P.toValuationSubring.comap emb25.toRingHom = Q.toValuationSubring} := hdegree.1.to_subtype
    have hcard := Nat.card_le_card_of_injective f hf
    rw [hdegree.2] at hcard
    simpa only [Nat.card_fin] using hcard

end N25
