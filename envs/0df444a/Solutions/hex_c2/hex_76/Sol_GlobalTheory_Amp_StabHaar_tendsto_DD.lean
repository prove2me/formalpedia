-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.tendsto_DD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:03:00.956475+00:00
-- url     : https://prove2.me/submissions/31c72f87-3d51-4e55-a946-679b8916add2

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Theorems.hex_da.hex_3d.Thm_GlobalTheory_Amp_StabHaar_DD_conj
import Theorems.hex_44.hex_cf.Thm_GlobalTheory_Amp_StabHaar_N_entry
import Theorems.hex_2c.hex_b1.Thm_GlobalTheory_Amp_StabHaar_ep_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution {n : Mat k r} (hn : n ∈ Nset k r) :
    Tendsto (fun m => DD k r (ep m) * n * (DD k r (ep m))⁻¹) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℕ => ep m) atTop (𝓝 0) := by
    show Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hep : Tendsto (fun m : ℕ => ((ep m : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp h0
    rw [Complex.ofReal_zero] at h
    exact h
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have he : ∀ m : ℕ, (DD k r (ep m) * n * (DD k r (ep m))⁻¹) i j =
      ((ep m : ℝ) : ℂ) ^ pw k r i * n i j * (((ep m : ℝ) : ℂ) ^ pw k r j)⁻¹ := fun m => DD_conj (ep_ne m) n i j
  refine (tendsto_congr he).2 ?_
  by_cases hij : pw k r i ≤ pw k r j
  · have hn' := N_entry hn i j hij
    have hc : ∀ m : ℕ, ((ep m : ℝ) : ℂ) ^ pw k r i * n i j * (((ep m : ℝ) : ℂ) ^ pw k r j)⁻¹ = (1 : Mat k r) i j := by
      intro m
      have hne : ((ep m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ep_ne m
      rw [hn', Matrix.one_apply]
      by_cases hh : i = j
      · subst hh
        rw [if_pos rfl, mul_one, mul_inv_cancel₀ (zpow_ne_zero _ hne)]
      · rw [if_neg hh, mul_zero, zero_mul]
    exact (tendsto_congr hc).2 tendsto_const_nhds
  · push_neg at hij
    have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    rw [Matrix.one_apply, if_neg hne]
    have hpos : 0 ≤ pw k r i - pw k r j - 1 := by omega
    obtain ⟨d, hd⟩ : ∃ d : ℕ, pw k r i = pw k r j + ((d + 1 : ℕ) : ℤ) := by
      refine ⟨(pw k r i - pw k r j - 1).toNat, ?_⟩
      push_cast
      rw [Int.toNat_of_nonneg hpos]
      ring
    have hc : ∀ m : ℕ, ((ep m : ℝ) : ℂ) ^ pw k r i * n i j * (((ep m : ℝ) : ℂ) ^ pw k r j)⁻¹ =
        n i j * ((ep m : ℝ) : ℂ) ^ (d + 1) := by
      intro m
      have hne' : ((ep m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ep_ne m
      have hz : ((ep m : ℝ) : ℂ) ^ pw k r j ≠ 0 := zpow_ne_zero _ hne'
      rw [hd, zpow_add₀ hne', zpow_natCast]
      rw [show ∀ x y z : ℂ, x * y * z * x⁻¹ = (x * x⁻¹) * (z * y) from fun x y z => by ring]
      rw [mul_inv_cancel₀ hz, one_mul]
    refine (tendsto_congr hc).2 ?_
    have h5 : Tendsto (fun m : ℕ => n i j * ((ep m : ℝ) : ℂ) ^ (d + 1)) atTop (𝓝 (n i j * 0 ^ (d + 1))) :=
      tendsto_const_nhds.mul (hep.pow (d + 1))
    simpa using h5
end GlobalTheory.Amp.StabHaar
