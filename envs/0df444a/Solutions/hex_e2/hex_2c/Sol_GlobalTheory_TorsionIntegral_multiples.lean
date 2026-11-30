-- Prove2me | solution 1 for GlobalTheory.TorsionIntegral.multiples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:07:28.312285+00:00
-- url     : https://prove2.me/submissions/e74e073e-c53b-4790-ad5d-fe97dd8e06c9

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Theorems.hex_21.hex_89.Thm_GlobalTheory_TorsionIntegral_recip_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.TorsionIntegral
open IsLocalRing
namespace GlobalTheory.TorsionIntegral
theorem _root_.solution (L : PeriodPair) (W : ValuationSubring ℂ) (h2 : (2 : ℂ)⁻¹ ∈ W)
    (hg2 : L.g₂ ∈ W) (hg3 : L.g₃ ∈ W) {t : ℂ} (ht : t ∉ L.lattice) (s : W)
    (hs : L.weierstrassP t * s = 1) (hs0 : residue W s = 0) (k : ℕ) :
    (∃ a : W, residue W a = (k : ResidueField W) ^ 2 ∧ IsRecip L (k * t) (a * s)) ∧
    (∃ a : W, residue W a = ((k + 1 : ℕ) : ResidueField W) ^ 2 ∧
      IsRecip L ((k + 1 : ℕ) * t) (a * s)) := by
  induction k with
  | zero =>
    exact ⟨⟨0, by simp, Or.inl (by simp)⟩, ⟨1, by simp, Or.inr (by simpa using ⟨ht, hs⟩)⟩⟩
  | succ k ih =>
    obtain ⟨⟨b, hb, rb⟩, ⟨a, ha, ra⟩⟩ := ih
    refine ⟨⟨a, ha, ra⟩, ?_⟩
    let h : W := ⟨2⁻¹, h2⟩
    let g2 : W := ⟨L.g₂, hg2⟩
    let g3 : W := ⟨L.g₃, hg3⟩
    let D : W := (1 + g2 * h ^ 2 * a * s ^ 2) ^ 2 + g3 * a * s ^ 3 * (a + 1)
    let N : W := 2 * (a + 1) - g2 * h * a * s ^ 2 * (a + 1) - g3 * a ^ 2 * s ^ 3
    have hD1 : residue W D = 1 := by simp [D, hs0]
    have hN1 : residue W N = 2 * (residue W a + 1) := by simp [N, hs0, map_ofNat]
    have hDu : IsUnit D := (residue_ne_zero_iff_isUnit D).1 (by rw [hD1]; exact one_ne_zero)
    obtain ⟨d, hd⟩ := hDu.exists_right_inv
    have hd1 : residue W d = 1 := by
      have := congrArg (residue W) hd
      rwa [map_mul, hD1, one_mul, map_one] at this
    have hdC : (D : ℂ) * d = 1 := by exact_mod_cast congrArg (fun x : W => (x : ℂ)) hd
    have eD : (1 + L.g₂ / 4 * (a * s) * s) ^ 2 + L.g₃ * (a * s) * s * (a * s + s) = (D : ℂ) := by
      simp [D, h, g2, g3]; ring
    have eN : 2 * (a * s + s) - L.g₂ / 2 * (a * s) * s * (a * s + s) - L.g₃ * (a * s) ^ 2 * s ^ 2 =
        (N : ℂ) * s := by
      have : ((2 : W) : ℂ) = 2 := rfl
      simp [N, h, g2, g3, this]; ring
    have hD0 : (D : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hdC
    have key := recip_add L (s4 := b * s) ra ht hs
      (by rwa [show ((k + 1 : ℕ) : ℂ) * t - t = k * t by push_cast; ring]) (by rw [eD]; exact hD0)
    rw [eD, eN] at key
    refine ⟨N * d - b, ?_, ?_⟩
    · rw [map_sub, map_mul, hN1, hd1, ha, hb]; push_cast; ring
    · convert key using 1
      · push_cast; ring
      · rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right hdC]; push_cast; ring
end GlobalTheory.TorsionIntegral
