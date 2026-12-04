-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_horizontalAt_a8c8b34a8199
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:24:41.923443+00:00
-- url     : https://prove2.me/submissions/4b2924d1-4c7e-4458-bce1-95e92b3e0862

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_b4.hex_57.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_mul_prod_a71add7418f0
import Theorems.hex_c0.hex_00.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_eq_chowHeight_7d8a7848fa01
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_0e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_proof_d2fd3db9293e
import Theorems.hex_d0.hex_41.Thm_P2M_GroundTheory_Heights__Heights_BaseChangeAvoid_proof_7cc393463f22
import Theorems.hex_a5.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_proof_0e59d74b380d
import Theorems.hex_8a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_proof_9f7a68bbdf98
import Theorems.hex_be.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExtend_proof_14040d77a0cf
import Theorems.hex_a6.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_proof_0a9ffdd46c66
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_01.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecursion_proof_551609a7f0f6
import Theorems.hex_92.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_proof_3c289e5b675c
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_proof_bfbcefa7fcd9
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_99.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IncIdealBelow_proof_347cc2a95877
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_09.hex_47.Thm_P2M_GroundTheory_Heights__Heights_IncidenceZeroLocus_proof_d2bcebd65e98
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_1d.hex_24.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_proof_bf27ffa11a53
import Theorems.hex_e8.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_proof_15777780f510
import Theorems.hex_78.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_ComplexChowFormToChowForm_proof_775875bd000c
import Theorems.hex_f5.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_DivCycleGeneric_proof_19c8cc37fe81
import Theorems.hex_43.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_DivSuppHorizontalArithVar_proof_16edd21d2752
import Theorems.hex_f9.hex_af.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_of_isChowForm_129f76209172
import Theorems.hex_a5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_proof_d5922d801c8e
import Theorems.hex_93.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_proof_e8c42df3799a
import Theorems.hex_32.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RadicalBaseChange_proof_fda9669ff964
import Theorems.hex_e9.hex_29.Thm_P2M_GroundTheory_Heights__Heights_RecQOfRecursion_divCycle_apply_70c37bfa12bc
import Theorems.hex_02.hex_19.Thm_P2M_GroundTheory_Heights__Heights_RecQOfRecursion_exists_C_mul_of_isChowForm_6628fc869e62
import Theorems.hex_0a.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_RecQOfRecursion_ne_zero_of_isChowFormCycle_98bd857a68c7
import Theorems.hex_6e.hex_77.Thm_P2M_GroundTheory_Heights__Heights_RecQOfRecursion_proof_ff7660ddc2d5
import Theorems.hex_60.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_proof_bddbab880594
import Theorems.hex_84.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_VerticalPartGauss_isChowForm_genericIdeal_bbb2eb08edc5
import Theorems.hex_d1.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartDomain_proof_21ce6d6c2573
import Theorems.hex_ef.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartPointTrdeg_proof_12869b5671bd
import Theorems.hex_78.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_proof_5ea1ab7636cd
import Theorems.hex_80.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowNormFormGeneric_proof_fa4fec175ea3
import Theorems.hex_69.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowNormForm_proof_f6470eb724c4
import Theorems.hex_b3.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDegree_proof_68e50720dc8e
import Theorems.hex_43.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDvd_proof_c26640242149
import Theorems.hex_26.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Vertical_CodimOnePrimeAvoid_proof_831a604c3c86
import Theorems.hex_82.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Vertical_DerivSpanTrdeg_proof_453f030cdeef
import Theorems.hex_cc.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreClosedComponent_proof_f184af0dda16
import Theorems.hex_ba.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCompDim_proof_408f77c658d7
import Theorems.hex_32.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCut_proof_03cffe778f86
import Theorems.hex_02.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FiniteOrd_proof_116ce7704fa7
import Theorems.hex_ea.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FreeParAlgIndep_proof_97552018069d
import Theorems.hex_5d.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussDVR_proof_7cec4fb464b7
import Theorems.hex_9c.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussEq_proof_40345398bcfa
import Theorems.hex_f4.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_proof_c7ec941a8f81
import Theorems.hex_f8.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecDomain_proof_c1a222b85f9e
import Theorems.hex_e9.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecKer_proof_655d92c77234
import Theorems.hex_23.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecSeparable_proof_6e94edb29636
import Theorems.hex_c3.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFibreDrop_proof_17e85410d2f3
import Theorems.hex_ca.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFormsKer_proof_0f7a8f347bb0
import Theorems.hex_21.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_IncidenceNull_proof_16442ed8c79d
import Theorems.hex_f8.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_proof_ad84518a0f0a
import Theorems.hex_0d.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Vertical_Main_proof_672bfefe9f51
import Theorems.hex_92.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormDvd_proof_fe9f2267a875
import Theorems.hex_1b.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormEval_proof_90bb5aef2d2d
import Theorems.hex_3c.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormIrreducible_proof_dc3d921e3e2c
import Theorems.hex_4e.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormLocalization_proof_32fc6cd719d5
import Theorems.hex_be.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormIdentity_proof_a9df3967635c
import Theorems.hex_83.hex_80.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormLength_proof_f28ebae2fbe8
import Theorems.hex_5f.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_OrdEq_proof_dc4e6a51d451
import Theorems.hex_c9.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParAlgIndep_proof_e1c5efead5be
import Theorems.hex_0e.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParDVRIsDVR_proof_89ccb0a7b1eb
import Theorems.hex_9a.hex_95.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParFracIsFractionRing_proof_ca1b5eb77810
import Theorems.hex_ce.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveScale_proof_a7a57f4f44d3
import Theorems.hex_4f.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveUnit_proof_387162804e13
import Theorems.hex_73.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ResidueAlgIndep_proof_508eb810a7fa
import Theorems.hex_34.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFieldChange_proof_8385afe2af7e
import Theorems.hex_7b.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgField_proof_730301ea002c
import Theorems.hex_a3.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_proof_274e432fb2b0
import Theorems.hex_c8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBFinite_proof_7dd2ab686244
import Theorems.hex_d4.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBGeneric_proof_871bb7272d80
import Theorems.hex_fe.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBLinInj_proof_7e8f3cf8cc60
import Theorems.hex_ed.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBTorsionFree_proof_5499ef21601c
import Theorems.hex_c1.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecIdealOfPrime_proof_7b1f67fe69a9
import Theorems.hex_08.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecLinNZD_proof_78ad207adbde
import Theorems.hex_d5.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecPointSeparable_proof_6e496c6bd361
import Theorems.hex_1b.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_proof_b8b519fe2ec3
import Theorems.hex_d0.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecCompDim_proof_172508824a98
import Theorems.hex_43.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecFirstNeField_proof_780325c50d42
import Theorems.hex_3e.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecLength_proof_5a3f61a13b5b
import Theorems.hex_fb.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecMax_proof_cbb06f69eb13
import Theorems.hex_da.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecResidue_proof_62605cd37d88
import Theorems.hex_67.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertSpec_proof_5605baf82bc9
import Theorems.hex_ba.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertTermEq_proof_84fc7ba4561c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}
open Classical
namespace GroundTheory.Heights₂.Heights.ChowHeightRecQ
theorem _root_.solution (S : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S)
    {e δ : ℕ} {P : Ideal (MRing (PBlk n))} {f : MvPolynomial (Fin (e + 1 + 1) × Fin n) ℚ} {u : Fin n → ℤ}
    {g : Ideal (MRing (PBlk n)) → MvPolynomial (Fin (e + 1) × Fin n) ℚ} {d : Ideal (MRing (PBlk n)) → ℕ}
    (hP : IsArithVar P (e + 1 + 1))
    (hf : ReciprocityTheory.ChartRestriction.G.Geo.IsChowForm (Int.castRingHom ℂ) (IndefiniteRowSideFullHecke.ArithBezout.finIdeal P) (e + 1) δ
      (map (Rat.castHom ℂ) f))
    (hu : IndefiniteRowSideFullHecke.ArithBezout.linForm u ∉ P)
    (hg : ∀ W ∈ divSupp P (IndefiniteRowSideFullHecke.ArithBezout.linForm u), IsHorizontal W →
      ReciprocityTheory.ChartRestriction.G.Geo.IsChowForm (Int.castRingHom ℂ) (IndefiniteRowSideFullHecke.ArithBezout.finIdeal W) e (d W)
        (map (Rat.castHom ℂ) (g W)))
    (hcyc : IsChowFormCycle (divCycle (ObjectsChow.genericIdeal P) fun j => (u j : ℚ)) (e + 1)
      (specFirst f fun j => (u j : ℚ))) :
    chowHtAt (ObjectsHeight.ofPointMatrix S hS) (e + 1) δ (specFirst f fun j => (u j : ℚ)) =
      ∑ᶠ W ∈ divSupp P (IndefiniteRowSideFullHecke.ArithBezout.linForm u),
        (multAt (P ⊔ Ideal.span {IndefiniteRowSideFullHecke.ArithBezout.linForm u}) W : ℝ) *
          (if IsHorizontal W then IndefiniteRowSideFullHecke.ArithBezout.chowHeight S (g W) (d W) else 0) := by
  set s := IndefiniteRowSideFullHecke.ArithBezout.linForm u
  set Zh := (ReciprocityTheory.ChartRestriction.G.Geo.divCycle P s).filter IsHorizontal with hZh
  have hmem : ∀ W ∈ Zh.support, W ∈ divSupp P s ∧ IsHorizontal W := by
    intro W hW
    rw [hZh, Finsupp.support_filter, Finset.mem_filter, Finsupp.mem_support_iff,
      RecQOfRecursion.divCycle_apply] at hW
    exact ⟨by_contra fun h => hW.1 (if_neg h), hW.2⟩
  have hgA : ∀ W ∈ Zh.support, IsChowForm (ObjectsChow.genericIdeal W) (e + 1) (g W) := fun W hW =>
    VerticalPartGauss.isChowForm_genericIdeal
      (ObjectsChow.DivSuppHorizontalArithVar.proof n (e + 1) P u W hP hu (hmem W hW).1 (hmem W hW).2)
      (hg W (hmem W hW).1 (hmem W hW).2)
  have hsfne := RecQOfRecursion.ne_zero_of_isChowFormCycle hcyc
  obtain ⟨c, hc, g', hg', hsf⟩ := hcyc
  have hD := ObjectsChow.DivCycleGeneric.proof n (e + 1) P u hP hu
  rw [hD] at hsf hg'
  have hpos : ∀ W ∈ Zh.support,
      ObjectsChow.genericIdeal W ∈ (Zh.mapDomain ObjectsChow.genericIdeal).support := by
    intro W hW
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain, Finsupp.sum_apply]
    have h1 := Finset.single_le_sum (f := fun a => Finsupp.single (ObjectsChow.genericIdeal a) (Zh a)
      (ObjectsChow.genericIdeal W)) (fun _ _ => Nat.zero_le _) hW
    simp only [Finsupp.single_eq_same] at h1
    exact (lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hW)) h1).ne'
  have hr : ∀ W ∈ Zh.support, ∃ r : ℚ, r ≠ 0 ∧ g' (ObjectsChow.genericIdeal W) = C r * g W :=
    fun W hW => RecQOfRecursion.exists_C_mul_of_isChowForm (hgA W hW) (hg' _ (hpos W hW))
  choose! r hr0 hr using hr
  have hsf' : specFirst f (fun j => (u j : ℚ)) =
      C (c * ∏ W ∈ Zh.support, r W ^ Zh W) * ∏ W ∈ Zh.support, g W ^ Zh W := by
    have hprod : ∏ W ∈ (Zh.mapDomain ObjectsChow.genericIdeal).support,
        g' W ^ (Zh.mapDomain ObjectsChow.genericIdeal) W =
          Zh.prod fun W m => g' (ObjectsChow.genericIdeal W) ^ m :=
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
    rw [hsf, hprod, Finsupp.prod, Finset.prod_congr rfl (fun W hW =>
      show g' (ObjectsChow.genericIdeal W) ^ Zh W = C (r W ^ Zh W) * g W ^ Zh W by
        rw [hr W hW, mul_pow, map_pow]), Finset.prod_mul_distrib, ← map_prod, map_mul, mul_assoc]
  have hgne : ∀ W ∈ Zh.support, g W ≠ 0 := fun W hW => (hgA W hW).1
  have hgm : ∀ W ∈ Zh.support, IsMultiHomog (d W) (g W) := fun W hW =>
    ObjectsChow.isMultiHomog_of_isChowForm (hg W (hmem W hW).1 (hmem W hW).2)
  have hc' : c * ∏ W ∈ Zh.support, r W ^ Zh W ≠ 0 :=
    mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun W hW => pow_ne_zero _ (hr0 W hW))
  have hδ : δ = ∑ W ∈ Zh.support, Zh W * d W := by
    have h1 : IsMultiHomog δ (specFirst f fun j => (u j : ℚ)) :=
      (ObjectsChow.isMultiHomog_of_isChowForm hf).specFirst _
    have h2 : IsMultiHomog (∑ W ∈ Zh.support, Zh W * d W) (specFirst f fun j => (u j : ℚ)) := by
      rw [hsf']
      unfold IsMultiHomog
      have := (isWeightedHomogeneous_C (groupWeight (e + 1) n) (c * ∏ W ∈ Zh.support, r W ^ Zh W)).mul
        (IsWeightedHomogeneous.prod Zh.support (fun W => g W ^ Zh W)
          (fun W => Zh W • fun _ : Fin (e + 1) => d W) fun W hW => (hgm W hW).pow (Zh W))
      convert this using 1
      funext i
      simp [Finset.sum_apply]
    exact congrFun (IsWeightedHomogeneous.inj_right hsfne h1 h2) 0
  rw [hsf', hδ, chowHtAt_C_mul_prod _ Zh.support (⇑Zh) d g hgne hc']
  simp_rw [chowHtAt_eq_chowHeight S hS]
  rw [finsum_mem_eq_finite_toFinset_sum _ (ReciprocityTheory.ChartRestriction.G.Geo.divSupp_finite P s)]
  refine (Finset.sum_subset (fun W hW => (ReciprocityTheory.ChartRestriction.G.Geo.divSupp_finite P s).mem_toFinset.mpr
    (hmem W hW).1) ?_).trans (Finset.sum_congr rfl fun W hW => ?_)
  · intro W _ hW
    rw [Finsupp.mem_support_iff, not_not] at hW
    rw [hW, Nat.cast_zero, zero_mul]
  · have hWd : W ∈ divSupp P s := (ReciprocityTheory.ChartRestriction.G.Geo.divSupp_finite P s).mem_toFinset.mp hW
    rw [hZh, Finsupp.filter_apply, RecQOfRecursion.divCycle_apply, if_pos hWd]
    split_ifs <;> simp
end GroundTheory.Heights₂.Heights.ChowHeightRecQ
