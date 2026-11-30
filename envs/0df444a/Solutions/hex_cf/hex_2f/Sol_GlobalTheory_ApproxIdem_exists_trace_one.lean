-- Prove2me | solution 1 for GlobalTheory.ApproxIdem.exists_trace_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:29.389255+00:00
-- url     : https://prove2.me/submissions/ce32bb2e-d50a-4ac8-b4ba-55faf7ae8b36

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_63.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceOne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_f7.Thm_GlobalTheory_QuadSubfield_quadratic_subfield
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.QuadSubfield GlobalTheory.PlaceComponents
open GlobalTheory GlobalTheory.ApproxIdem
namespace GlobalTheory.ApproxIdem
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] (h : Formalism.L2.Ker.SplitK D p) :
    ∃ (e : 𝓞 D.host.K) (k n : ℤ), (e : D.host.K) + conjK D e = 1 + p * k ∧ (e : D.host.K) * conjK D e = p * n := by
  obtain ⟨-, σ, θ, hσ, hθ, hσθ, -, hint, -⟩ := quadratic_subfield D
  have e : conjK D θ = -θ := (Subtype.ext (hσ θ).symm : conjK D θ = σ θ).trans hσθ
  by_cases h2 : p = 2
  · subst h2
    have hd16 : D.host.d % 16 = 7 := D.host.hyp.2.2.2.1
    obtain ⟨m, hm⟩ : ∃ m : ℕ, D.host.d + 1 = 8 * m := ⟨(D.host.d + 1) / 8, by omega⟩
    have hm' : (D.host.d : D.host.K) + 1 = 8 * (m : D.host.K) := by exact_mod_cast hm
    refine ⟨⟨(1 + θ) / 2, hint⟩, 0, m, ?_, ?_⟩
    · change (1 + θ) / 2 + conjK D ((1 + θ) / 2) = _
      rw [map_div₀, map_add, map_one, map_ofNat, e]
      push_cast; ring
    · change (1 + θ) / 2 * conjK D ((1 + θ) / 2) = _
      rw [map_div₀, map_add, map_one, map_ofNat, e]
      push_cast
      linear_combination (-1 / 4 : D.host.K) * hθ + (1 / 4 : D.host.K) * hm'
  · have hj : jacobiSym (-(D.host.d : ℤ)) p = 1 := h.resolve_left h2
    obtain ⟨a, ha⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [← jacobiSym.legendreSym.to_jacobiSym] at hj
      rw [(legendreSym.eq_zero_iff p _).2 (by simpa using ha)] at hj
      exact zero_ne_one hj
    have h20 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
      rw [ZMod.natCast_eq_zero_iff] at this
      exact h2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
    obtain ⟨A, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨T, hT⟩ := ZMod.intCast_surjective (2 * (A : ZMod p))⁻¹
    obtain ⟨k, hk⟩ : (p : ℤ) ∣ T * (2 * A) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hT, inv_mul_cancel₀ (mul_ne_zero h20 ha0), sub_self]
    obtain ⟨n, hn⟩ : (p : ℤ) ∣ A * A + D.host.d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at ha ⊢
      rw [← ha]; ring
    have hθi : IsIntegral ℤ θ := by
      have : θ = (1 + θ) / 2 + (1 + θ) / 2 - 1 := by ring
      rw [this]
      exact (hint.add hint).sub isIntegral_one
    have hk' : (T : D.host.K) * (2 * A) - 1 = p * k := by exact_mod_cast hk
    have hn' : (A : D.host.K) * A + D.host.d = p * n := by exact_mod_cast hn
    have hI : IsIntegral ℤ ((T : D.host.K) * (A + θ)) :=
      (isIntegral_algebraMap (R := ℤ) (x := T)).mul ((isIntegral_algebraMap (R := ℤ) (x := A)).add hθi)
    refine ⟨⟨(T : D.host.K) * (A + θ), hI⟩, k, T ^ 2 * n, ?_, ?_⟩
    · change (T : D.host.K) * (A + θ) + conjK D ((T : D.host.K) * (A + θ)) = _
      rw [map_mul, map_add, map_intCast, map_intCast, e]
      linear_combination hk'
    · change (T : D.host.K) * (A + θ) * conjK D ((T : D.host.K) * (A + θ)) = _
      rw [map_mul, map_add, map_intCast, map_intCast, e]
      push_cast
      linear_combination (T : D.host.K) ^ 2 * hn' - (T : D.host.K) ^ 2 * hθ
end GlobalTheory.ApproxIdem
