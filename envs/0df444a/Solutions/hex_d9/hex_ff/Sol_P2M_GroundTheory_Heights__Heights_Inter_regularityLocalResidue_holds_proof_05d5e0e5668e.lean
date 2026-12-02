-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_proof_05d5e0e5668e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:02:16.422345+00:00
-- url     : https://prove2.me/submissions/613da59d-cdef-4d72-9231-bef8e4532723

import Mathlib
import Definitions.hex_6b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsTerRest
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsUnitOfNumMem
import Theorems.hex_b3.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_chart_field_card_fafe5c5a2f24
import Theorems.hex_00.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_frHom_eq_zero_iff_cc85a26563f0
import Theorems.hex_67.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_exists_rep_569c3fcb9a3c
import Theorems.hex_9d.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_not_isUnit_of_num_mem_4d37773cee31
import Theorems.hex_44.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_coe_chartMap_8edc370776b7
import Theorems.hex_d2.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_frHom_X_ne_zero_1717d23a360b
import Theorems.hex_37.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_chartMap_form_f055cef6c4da
import Theorems.hex_f9.hex_76.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_coordProd_not_mem_ea4019939c96
import Theorems.hex_32.hex_64.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_coordProd_8cb4f1e2e87b
import Theorems.hex_a9.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Inter_arithVarZero_56f17dda19d2
import Theorems.hex_dd.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_coordProd_not_mem
import Theorems.hex_b4.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_coordProd
import Theorems.hex_63.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_Geo_charOf_prime
import Theorems.hex_98.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_Geo_dim_quot_minimal_add_one
import Theorems.hex_d1.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_of_mem_minimalPrimes
import Theorems.hex_69.hex_06.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_G_Geo_withBot_eq_of_add_one_58e311162724b416


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open regularityLocalResidue_holds
namespace GroundTheory.Heights₂.Heights.Inter
namespace regularityLocalResidue_holds
theorem _root_.solution : regularityLocalResidue_holds.Statement := by
  intro K _ ι _ P s a W b hP hs hsP hW _
  classical
  obtain ⟨hK, ⟨hPp, hPh, -⟩, -, hPdim⟩ := hP
  obtain ⟨hWmin, hWrel⟩ := hW
  have : P.IsPrime := hPp
  have hWp : W.IsPrime := hWmin.1.1
  have hPW : P ≤ W := le_sup_left.trans hWmin.1.2
  have hWmh : IsMultiHomogIdeal W := isMultiHomogIdeal_of_mem_minimalPrimes hPh hs hWmin
  have hdim : ringKrullDim (MRing ι ⧸ W) = ((0 + Fintype.card K : ℕ) : WithBot ℕ∞) := by
    have h1 := dim_quot_minimal_add_one P W s hsP hWmin
    rw [hPdim] at h1
    exact withBot_eq_of_add_one (by rw [h1, show 1 + Fintype.card K = 0 + Fintype.card K + 1 by omega])
  have hvert : ¬ IsHorizontal W := fun hh => arithVarZero K ι W ⟨hK, ⟨hWp, hWmh, hWrel⟩, hh, hdim⟩
  have : Fact (charOf W).Prime := ⟨charOf_prime hWp hvert⟩
  have hp : (C ((charOf W : ℕ) : ℤ) : MRing ι) ∈ W := by
    have hgen := Submodule.IsPrincipal.generator_mem (W.comap (C : ℤ →+* MRing ι))
    have : ((charOf W : ℕ) : ℤ) ∈ W.comap (C : ℤ →+* MRing ι) := by
      unfold charOf
      rw [Int.natCast_natAbs]
      rcases abs_choice (Submodule.IsPrincipal.generator (W.comap (C : ℤ →+* MRing ι))) with h | h <;> rw [h]
      · exact hgen
      · exact neg_mem hgen
    exact Ideal.mem_comap.mp this
  set T : ∀ k, ι k := fun k => (hWrel k).choose with hTdef
  have hT : ∀ k, (X ⟨k, T k⟩ : MRing ι) ∉ W := fun k => (hWrel k).choose_spec
  set J := W ⊔ Ideal.span (Set.range fun k => (X ⟨k, T k⟩ : MRing ι) - 1) with hJ
  have hgeo : geoNum 0 W b = ((Module.length ℤ (MRing ι ⧸ J)).toNat : ℤ) := by
    rw [geoNum, dif_pos hWrel]
  obtain ⟨hCf, hCfin, hCcard⟩ := chart_field_card hWmh hT hdim (charOf W) hp
  letI : Field (MRing ι ⧸ J) := hCf.toField
  let g := chartMap hPW T hT
  let χ := (IsLocalRing.residue (locRing P W)).comp g
  have hJχ : J ≤ RingHom.ker χ := by
    refine sup_le ?_ (Ideal.span_le.mpr ?_)
    · obtain ⟨S, hS, hWS⟩ := hWmh
      intro f hf
      rw [hWS] at hf
      refine (Ideal.span_le.mpr ?_) hf
      intro f hfS
      obtain ⟨a', ha'⟩ := hS f hfS
      have hfW : f ∈ W := hWS ▸ Ideal.subset_span hfS
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact not_isUnit_of_num_mem hWp hPW (chartMap_form hPW hT ha') hfW (AvoidRing.coordProd_not_mem hWp T hT a')
    · rintro _ ⟨k, rfl⟩
      have h1 : g (X ⟨k, T k⟩) = 1 := Subtype.ext (by
        rw [coe_chartMap, aeval_X, Subring.coe_one, inv_mul_cancel₀ (frHom_X_ne_zero hPW hT k)])
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, RingHom.comp_apply, h1, map_one, sub_self]
  let χb : MRing ι ⧸ J →+* IsLocalRing.ResidueField (locRing P W) := Ideal.Quotient.lift J χ fun f hf => hJχ hf
  have hχb : ∀ f, χb (Ideal.Quotient.mk J f) = χ f := fun f => Ideal.Quotient.lift_mk _ _ _
  have hsurj : Function.Surjective χb := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨u, v, a', hu, hv, hvW, e⟩ := exists_rep hWp x.2
    have hTa : frHom P (∏ k, (X ⟨k, T k⟩ : MRing ι) ^ a' k) ≠ 0 :=
      fun h => AvoidRing.coordProd_not_mem hWp T hT a' (hPW (frHom_eq_zero_iff.mp h))
    have hv0 : frHom P v ≠ 0 := fun h => hvW (hPW (frHom_eq_zero_iff.mp h))
    have hunit : IsUnit (g v) := by
      refine IsUnit.of_mul_eq_one ⟨_, mem_locRing_of_form hPW (AvoidRing.isMultiHomog_coordProd T a') hv hvW⟩
        (Subtype.ext ?_)
      show (g v : FractionRing (MRing ι ⧸ P)) * (frHom P _ * (frHom P v)⁻¹) = 1
      rw [← mul_assoc, chartMap_form hPW hT hv, mul_inv_cancel₀ hv0]
    have hxg : x * g v = g u := Subtype.ext (by
      refine mul_right_cancel₀ hTa ?_
      rw [Subring.coe_mul, mul_assoc, chartMap_form hPW hT hv, chartMap_form hPW hT hu, e])
    have hχv : χ v ≠ 0 := (hunit.map (IsLocalRing.residue (locRing P W))).ne_zero
    refine ⟨Ideal.Quotient.mk J u * (Ideal.Quotient.mk J v)⁻¹, ?_⟩
    rw [map_mul, map_inv₀, hχb, hχb, mul_inv_eq_iff_eq_mul₀ hχv]
    show _ = IsLocalRing.residue (locRing P W) x * IsLocalRing.residue (locRing P W) (g v)
    rw [← map_mul, hxg]
    rfl
  let eK : MRing ι ⧸ J ≃+* IsLocalRing.ResidueField (locRing P W) :=
    RingEquiv.ofBijective χb ⟨χb.injective, hsurj⟩
  refine ⟨Finite.of_equiv _ eK.toEquiv, ?_⟩
  rw [← Nat.card_congr eK.toEquiv, hCcard, hgeo, Int.toNat_natCast]
end regularityLocalResidue_holds
end GroundTheory.Heights₂.Heights.Inter
