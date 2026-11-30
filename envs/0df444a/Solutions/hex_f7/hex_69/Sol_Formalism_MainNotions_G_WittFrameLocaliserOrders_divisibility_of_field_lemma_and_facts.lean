-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.divisibility_of_field_lemma_and_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:00:33.813646+00:00
-- url     : https://prove2.me/submissions/aae53782-0c71-411a-acf6-e29e01fc3146

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_44.hex_82.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_otherVectorDegree_le_bound
import Theorems.hex_02.hex_38.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_homogeneous_component_mem
import Theorems.hex_a6.hex_6e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_map_letter_determinant
import Theorems.hex_e7.hex_f4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_dvd_of_dvd_components
import Theorems.hex_80.hex_e1.Thm_Formalism_G0_WalkSharpP_le_top
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hE : FieldMultidegreeDivisibility) (hB : IntegralToFieldBaseChange) (hC : ComponentsPreserveValuation)
    (hG : GaussQuotientIntegral) : Conclusion5 D := by
  intro O _ _ _ σN M r _ LL s A G th hinj hA _hlast hval hBp
  have hφ : Function.Injective (algebraMap (MvPolynomial σN O) (FractionRing (MvPolynomial σN O))) :=
    IsFractionRing.injective _ _
  obtain ⟨hE1, hE2⟩ := hE (FractionRing (MvPolynomial σN O)) (Fin M) LL r {i | i < s} A hinj
    (fun l => ⟨(hA l).2, (hA l).1⟩)
  have hsupp := MvPolynomial.support_map_of_injective G hφ
  have hdvd : letterDeterminant (FractionRing (MvPolynomial σN O)) A ^ (th - Bprime LL {i | i < s} A G).toNat ∣
      MvPolynomial.map (algebraMap (MvPolynomial σN O) (FractionRing (MvPolynomial σN O))) G := by
    apply dvd_of_dvd_components
    intro m hm
    have hle : (otherVectorDegree LL {i | i < s} A (fun i => multideg m i) : ℤ) ≤ Bprime LL {i | i < s} A G := by
      exact_mod_cast otherVectorDegree_le_bound LL {i | i < s} A G m (hsupp ▸ hm)
    have hv : (th : WithTop ℤ) ≤ valS LL {i | i < s}
        (multidegreeComponent (fun i => multideg m i)
          (MvPolynomial.map (algebraMap (MvPolynomial σN O) (FractionRing (MvPolynomial σN O))) G)) := by
      refine le_trans ?_ (hC _ _ LL r _ _ _)
      rw [hB]
      exact hval
    have h1 := hE1 _ _ (homogeneous_component_mem _ _) th hv (lt_of_le_of_lt hle hBp)
    exact dvd_trans (pow_dvd_pow _ (Int.toNat_le_toNat (by omega))) h1
  obtain ⟨Qt, hQt⟩ := hG (MvPolynomial σN O) (Fin M) r A hinj _ G hdvd
  refine ⟨Qt, hQt, ?_⟩
  intro J' t ht
  have hmap : MvPolynomial.map (algebraMap (MvPolynomial σN O) (FractionRing (MvPolynomial σN O))) G =
      letterDeterminant (FractionRing (MvPolynomial σN O)) A ^ (th - Bprime LL {i | i < s} A G).toNat *
        MvPolynomial.map (algebraMap (MvPolynomial σN O) (FractionRing (MvPolynomial σN O))) Qt := by
    conv_lhs => rw [hQt]
    rw [map_mul, map_pow, map_letter_determinant]
  have h2 := hE2 _ _ _ hmap J'
  rw [hB, hB] at h2
  have h3 := le_trans ht h2
  have hn : (((th - Bprime LL {i | i < s} A G).toNat : ℕ) : ℤ) = th - Bprime LL {i | i < s} A G :=
    Int.toNat_of_nonneg (by omega)
  rw [hn] at h3
  cases h : valS LL J' Qt with
  | top => exact le_top
  | coe z =>
    rw [h] at h3
    norm_cast at h3 ⊢
    omega
end Formalism.MainNotions.G.WittFrameLocaliserOrders
