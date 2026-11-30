-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_div_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:59:19.908267+00:00
-- url     : https://prove2.me/submissions/4656e818-aaf6-4633-8af1-befc7fde588e

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_2a.hex_15.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_quot_hom
import Theorems.hex_f4.hex_aa.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_pol_pow
import Theorems.hex_6d.hex_f6.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_detA_hom
import Theorems.hex_72.hex_a1.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_detA_ne
import Theorems.hex_f5.hex_bf.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_map_pol
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_80.hex_e1.Thm_Formalism_G0_WalkSharpP_le_top
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_12.hex_78.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_gauss_quotient_integral
import Theorems.hex_a6.hex_6e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_map_letter_determinant
import Theorems.hex_6b.hex_b8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_valuation_fraction_field_extension
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R0 : Type} [CommRing R0] [IsDomain R0] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r]
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hE : FieldMultidegreeDivisibility) (LL : Letters ι) (S : Set ι) (A : Fin r → ι) (hinj : Function.Injective A)
    (hA : ∀ l, A l ∈ S ∧ LL.vec (A l) = true) (d : ι → ℕ) (G : MvPolynomial (ι × Fin r) R0) (hG : G ∈ Pol R0 r d)
    (n : ℕ) (hval : (((otherVectorDegree LL S A d : ℤ) + (n : ℤ) : ℤ) : WithTop ℤ) ≤ valS LL S G) :
    ∃ Qt : MvPolynomial (ι × Fin r) R0, Qt ∈ Pol R0 r (d - n • dv_eA A) ∧ G = letterDeterminant R0 A ^ n * Qt ∧
      ∀ (S' : Set ι) (t : ℤ), ((t : ℤ) : WithTop ℤ) ≤ valS LL S' G → ((t - (n : ℤ) : ℤ) : WithTop ℤ) ≤ valS LL S' Qt := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨G, by simpa using hG, by simp, fun S' t ht => by simpa using ht⟩
  obtain ⟨hE1, hE2⟩ := hE (FractionRing R0) ι LL r S A hinj hA
  have hGm := dv_map_pol (algebraMap R0 (FractionRing R0)) d G hG
  have hv : (((otherVectorDegree LL S A d : ℤ) + (n : ℤ) : ℤ) : WithTop ℤ) ≤
      valS LL S (MvPolynomial.map (algebraMap R0 (FractionRing R0)) G) := by
    rw [valuation_fraction_field_extension R0 ι LL r S G]; exact hval
  have h1 := hE1 d _ hGm _ hv (by omega)
  have hn' : ((otherVectorDegree LL S A d : ℤ) + (n : ℤ) - (otherVectorDegree LL S A d : ℤ)).toNat = n := by omega
  rw [hn'] at h1
  obtain ⟨Qt, hQt⟩ := gauss_quotient_integral R0 ι r A hinj n G h1
  refine ⟨Qt, dv_quot_hom _ _ _ _ (dv_pol_pow _ _ (dv_detA_hom A) n) (pow_ne_zero _ (dv_detA_ne A hinj)) (hQt ▸ hG),
    hQt, ?_⟩
  intro S' t ht
  have hmap : MvPolynomial.map (algebraMap R0 (FractionRing R0)) G =
      letterDeterminant (FractionRing R0) A ^ n * MvPolynomial.map (algebraMap R0 (FractionRing R0)) Qt := by
    conv_lhs => rw [hQt]
    rw [map_mul, map_pow, map_letter_determinant]
  have h2 := hE2 _ _ _ hmap S'
  rw [valuation_fraction_field_extension R0 ι LL r S' G, valuation_fraction_field_extension R0 ι LL r S' Qt] at h2
  have h3 := le_trans ht h2
  cases h : valS LL S' Qt with
  | top => exact le_top
  | coe z =>
    rw [h] at h3
    norm_cast at h3 ⊢
    omega
end Formalism.MainNotions.G.symbolGeneratorData
