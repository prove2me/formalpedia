-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.int_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:26:02.65172+00:00
-- url     : https://prove2.me/submissions/bf8d7484-cb54-44dc-bb4f-c2c42abaa7a5

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Theorems.hex_31.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_exists_den
import Theorems.hex_26.hex_66.Thm_Formalism_MainNotions_BridgeLemma_mem_OF_iff
import Theorems.hex_1d.hex_af.Thm_Formalism_MainNotions_BridgeLemma_val_eq_one
import Theorems.hex_f6.hex_6b.Thm_Formalism_MainNotions_BridgeLemma_vFp_eq_one
import Theorems.hex_d4.hex_88.Thm_Formalism_MainNotions_BridgeLemma_mem_OF_of_alg
import Theorems.hex_29.hex_49.Thm_P2M_Formalism_MainNotions_BridgeLemma__E_int_787bbfea6b00
import Theorems.hex_50.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_cj_mem
import Theorems.hex_85.hex_74.Thm_Formalism_MainNotions_BridgeLemma_O_scal
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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


section
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Gen
section LocS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
private theorem vle_iff_valuation_le (x y : A.Fp) : (x ≤ᵥ y) ↔ valuation A.Fp x ≤ valuation A.Fp y := by
  first
  | exact Valuation.Compatible.vle_iff_le x y
  | exact Valuation.Compatible.vle_iff_le
  | exact ValuativeRel.vle_iff_le x y
  | exact ValuativeRel.vle_iff_le
  | exact (ValuativeRel.vle_iff_le x y).symm
  | simp [Valuation.Compatible.vle_iff_le]
private theorem mem_valuationSubring_iff_valuation_le_one (x : A.Fp) : x ∈ 𝒪[A.Fp] ↔ valuation A.Fp x ≤ 1 := by
  first
  | exact Valuation.mem_integer_iff _ _
  | exact Iff.rfl
  | (rw [← map_one (valuation A.Fp)]; exact vle_iff_valuation_le A x 1)
  | simp [Valuation.mem_integer_iff]
  | (rw [← map_one (valuation A.Fp), ← vle_iff_valuation_le A x 1]; exact Iff.rfl)
private theorem exists_integer_eq_algebraMap_integer (b : 𝓞 F) : ∃ z : 𝓞 E, (z : E) = algebraMap F E (b : F) := by
  have hb : IsIntegral ℤ (algebraMap F E (b : F)) := by
    first
    | exact IsIntegral.map (algebraMap F E).toIntAlgHom b.isIntegral_coe
    | exact (b.isIntegral_coe).algebraMap
  exact ⟨⟨algebraMap F E (b : F), hb⟩, rfl⟩
end LocS
section LocS2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
end LocS2
section LocGenS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {p : HeightOneSpectrum (𝓞 F)}
end LocGenS
section Typed
open Polynomial
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
variable {ell : ℕ} (sg : SplitAt A.Fp A.Ep A.cj ell)
end Typed
section Rec
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}
end Rec
section Rec2
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}
end Rec2
section Rec3
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}
end Rec3
end Formalism.MainNotions.BridgeLemma
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hinv : ∀ x, sig (sig x) = x) (hfix : ∀ x : E, sig x = x → ∃ a : F, algebraMap F E a = x) (x : E) :
    A.ιE x ∈ A.O ↔ atP p 1 x := by
  obtain ⟨tr, htr⟩ := hfix (x + sig x) (by rw [map_add, hinv, add_comm])
  obtain ⟨nm, hnm⟩ := hfix (x * sig x) (by rw [map_mul, hinv, mul_comm])
  have hq : x * x - algebraMap F E tr * x + algebraMap F E nm = 0 := by
    rw [htr, hnm]
    ring
  constructor
  · intro hx
    have hsx : A.ιE (sig x) ∈ A.O := by
      rw [← A.cj_ιE]
      exact cj_mem A _ hx
    have htrO : A.ιF tr ∈ 𝒪[A.Fp] := by
      apply mem_OF_of_alg A
      rw [← A.compat, htr, map_add]
      exact A.O.add_mem hx hsx
    have hnmO : A.ιF nm ∈ 𝒪[A.Fp] := by
      apply mem_OF_of_alg A
      rw [← A.compat, hnm, map_mul]
      exact A.O.mul_mem hx hsx
    obtain ⟨a1, ha1, z1, hz1⟩ := exists_den p tr ((mem_OF_iff A tr).1 htrO)
    obtain ⟨a2, ha2, z2, hz2⟩ := exists_den p nm ((mem_OF_iff A nm).1 hnmO)
    refine ⟨a1 * a2, fun h => (p.isPrime.mem_or_mem h).elim ha1 ha2, ?_⟩
    obtain ⟨U, hU⟩ := exists_integer_eq_algebraMap_integer (E := E) (a2 * z1)
    obtain ⟨V, hV⟩ := exists_integer_eq_algebraMap_integer (E := E) (a1 * a1 * a2 * z2)
    have hyint : IsIntegral (𝓞 E) (algebraMap F E ((a1 * a2 : 𝓞 F) : F) * x) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C U * Polynomial.X + Polynomial.C V, ?_, ?_⟩
      · first
        | monicity!
        | monicity
      · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_C, Polynomial.eval₂_X]
        have eU : algebraMap (𝓞 E) E U = algebraMap F E ((a2 : F) * (z1 : F)) := hU
        have eV : algebraMap (𝓞 E) E V = algebraMap F E ((a1 : F) * (a1 : F) * (a2 : F) * (z2 : F)) := hV
        have e1 : ((a1 * a2 : 𝓞 F) : F) = (a1 : F) * (a2 : F) := rfl
        rw [eU, eV, e1, ← hz1, ← hz2]
        simp only [map_mul]
        linear_combination (algebraMap F E (a1 : F) * algebraMap F E (a2 : F)) ^ 2 * hq
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyint
    rw [FractionalIdeal.mem_one_iff]
    exact ⟨w, hw⟩
  · rintro ⟨a, ha, hax⟩
    rw [FractionalIdeal.mem_one_iff] at hax
    obtain ⟨z, hz⟩ := hax
    have hzO : A.ιE (algebraMap F E (a : F) * x) ∈ A.O := by
      rw [← hz]
      exact ιE_int A z
    rw [map_mul, A.compat] at hzO
    have hv : valuation A.Fp (A.ιF (a : F)) = 1 := vFp_eq_one A _ (val_eq_one a ha)
    have hinvO : (A.ιF (a : F))⁻¹ ∈ 𝒪[A.Fp] := by
      (rw [mem_valuationSubring_iff_valuation_le_one A, map_inv₀, hv, inv_one]) <;> exact le_rfl
    have hne : A.ιF (a : F) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv
      exact zero_ne_one hv
    have h2 := O_scal A _ hinvO _ hzO
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at h2
    exact h2
end Formalism.MainNotions.BridgeLemma
