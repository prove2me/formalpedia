-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeDescent.const_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:46:20.524136+00:00
-- url     : https://prove2.me/submissions/79180c12-5194-4e22-b550-0a77084ecd72

import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_b8.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsDistPow
import Theorems.hex_dd.hex_86.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_isDist_pow
import Theorems.hex_29.hex_11.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_cancel
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ce.hex_7c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_mem_iff_le
import Theorems.hex_97.hex_05.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_mem_iff_le
import Theorems.hex_28.hex_d9.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_cont_phi_phi_eq
import Theorems.hex_70.hex_76.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_isDist_p
import Theorems.hex_43.hex_c4.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_p_succ
import Theorems.hex_a7.hex_d1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_l_eq_unit_mul_pow
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace ArcLengthThreeDescent
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) (b₁ y κ K : ℕ) (x : O) (α β : O⟦X⟧)
    (h : C ((l : O) ^ κ) * α - C x * P.p 1 ^ b₁ = P.p 2 ^ y * β)
    (hK : cont ϖ (P.p 1 ^ y) ((X : O⟦X⟧) ^ b₁) ≤ ((eO (O := O) l * K : ℕ) : ℕ∞)) :
    ∃ X₂ : O, (l : O) ^ κ * X₂ = (l : O) ^ K * x := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨a, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
  obtain ⟨v, hv⟩ := l_eq_unit_mul_pow hϖ P.hl0
  set E := eO (O := O) l with hE
  by_cases hle : E * κ ≤ E * K + a
  · refine ⟨(v : O) ^ K * ((v⁻¹ : Oˣ) : O) ^ κ * ϖ ^ (E * K + a - E * κ) * w, ?_⟩
    have key : ϖ ^ (E * κ) * ϖ ^ (E * K + a - E * κ) = ϖ ^ (E * K) * ϖ ^ a := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hvv : (v : O) ^ κ * ((v⁻¹ : Oˣ) : O) ^ κ = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [hw, hv, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    linear_combination ((v : O) ^ K * (w : O) * ϖ ^ (E * κ) * ϖ ^ (E * K + a - E * κ)) * hvv +
      ((v : O) ^ K * (w : O)) * key
  · exfalso
    push Not at hle
    have hlk : (C ((l : O) ^ κ) : O⟦X⟧) = C ((v : O) ^ κ) * C ϖ ^ (E * κ) := by
      rw [hv, mul_pow, ← pow_mul]
      simp only [map_mul, map_pow]
    have hmem : C ϖ ^ a * (C (w : O) * P.p 1 ^ b₁) ∈
        Ideal.span {C ϖ ^ (a + (E * κ - a)), P.p 2 ^ y} := by
      have e1 : C ϖ ^ a * (C (w : O) * P.p 1 ^ b₁) = C x * P.p 1 ^ b₁ := by
        rw [hw, map_mul, map_pow]; ring
      have e2 : a + (E * κ - a) = E * κ := by omega
      rw [e1, e2, Ideal.mem_span_pair]
      exact ⟨C ((v : O) ^ κ) * α, -β, by linear_combination h - α * hlk⟩
    have hmem2 := ArcLengthThreeDescent.cancel hϖ (ArcLengthThreeDescent.isDist_pow (P.isDist_p 2) y) a (E * κ - a) hmem
    have hmem3 : P.p 1 ^ b₁ ∈ Ideal.span {C ϖ ^ (E * κ - a), P.p 2 ^ y} := by
      have := Ideal.mul_mem_left _ (C ((w⁻¹ : Oˣ) : O)) hmem2
      rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at this
    rw [ContD.mem_iff_le] at hmem3
    have hdesc : cont ϖ (P.p 2 ^ y) (P.p 1 ^ b₁) = cont ϖ (P.p 1 ^ y) ((X : O⟦X⟧) ^ b₁) := by
      have := P.cont_phi_phi_eq hϖ (ArcLengthThreeDescent.isDist_pow (P.isDist_p 1) y) ((X : O⟦X⟧) ^ b₁)
      have e1 : P.φ (P.p 1) = P.p 2 := (P.p_succ 1).symm
      have e0 : P.φ X = P.p 1 := rfl
      rwa [map_pow, map_pow, e1, e0] at this
    rw [hdesc] at hmem3
    have h3 := hmem3.trans hK
    have h4 : E * κ - a ≤ E * K := by exact_mod_cast h3
    omega
end ArcLengthThreeDescent
end Formalism.MainNotions.N.FrobeniusPowerSeries
