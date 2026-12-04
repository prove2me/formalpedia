-- Prove2me | solution 1 for GlobalTheory.HWL.Rational.idem_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:59.29+00:00
-- url     : https://prove2.me/submissions/f4b54681-46d1-42bd-959e-3eca16a2b190

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_f6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixFrobeniusSubOneBijectiveModSubring
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
import Theorems.hex_f1.hex_17.Thm_GlobalTheory_HWL_Rational_idem_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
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
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Decompl
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {R E B : Type} [CommRing R] [CommRing E] [CommRing B] {p : ℕ}
namespace GlobalTheory.HWL.Rational
theorem _root_.solution (ι : B →+* R) (τ : B) (hu : IsUnit (ι τ)) (hinj : Function.Injective ι)
    (htf : ∀ x : R, (p : R) * x = 0 → x = 0)
    (hsep : ∀ x : R, (∀ k : ℕ, ∃ r, x = (p : R) ^ k * r) → x = 0)
    (hsat : ∀ (y : B) (x : R), ι y = (p : R) * x → ∃ y', ι y' = x)
    (hnear : ∀ x : R, (∀ m, Near ι p (ι τ) m x) → ∃ r, x = (p : R) * r)
    (ε c d w : B) (N : ℕ) (hε : ε * ε = ε) (hcd : (p : B) = c * d) (hd : d ^ (N + 1) = (p : B) * w)
    (h : Near ι p (ι τ) 1 (ι (c * ε))) : ε = 0 := by
  obtain ⟨u, hu'⟩ := hu
  have hinv : (↑u⁻¹ : R) * ι τ = 1 := by rw [← hu', Units.inv_mul]
  have hinv2 : ι τ * (↑u⁻¹ : R) = 1 := by rw [← hu', Units.mul_inv]
  obtain ⟨a, r, har⟩ := h
  obtain ⟨r0, hr0⟩ := hsat (c * ε - τ * a) r (by rw [map_sub, har, map_mul]; ring)
  have h1 : c * ε = τ * a + (p : B) * r0 := hinj (by
    rw [har]
    simp only [map_add, map_mul, map_natCast, hr0]
    ring)
  have h2 : (p : B) * ε = τ * (d * a) + (p : B) * (d * r0) := by
    linear_combination d * h1 + ε * hcd
  have h3 := congrArg ι h2
  simp only [map_add, map_mul, map_natCast] at h3
  obtain ⟨s, hs⟩ := hsat (d * a) (↑u⁻¹ * (ι ε - ι d * ι r0)) (by
    rw [map_mul]
    linear_combination (-(↑u⁻¹ : R)) * h3 - ι d * ι a * hinv)
  have h5 : ε = d * r0 + τ * s := by
    have h4 : ι ε = ι (d * r0 + τ * s) := by
      rw [map_add, map_mul, map_mul, hs]
      linear_combination -(ι ε - ι d * ι r0) * hinv2
    exact hinj h4
  obtain ⟨k, hk⟩ := sub_dvd_pow_sub_pow (d * r0 + τ * s) (d * r0) (N + 1)
  rw [← h5] at hk
  have e1 := idem_pow hε N
  have h6 : ε = τ * (s * k) + (p : B) * (w * r0 ^ (N + 1)) := by
    linear_combination -e1 + hk + r0 ^ (N + 1) * hd + k * h5
  have hN : ∀ m, Near ι p (ι τ) m (ι ε) := by
    intro m
    obtain ⟨k2, hk2⟩ := sub_dvd_pow_sub_pow (τ * (s * k) + (p : B) * (w * r0 ^ (N + 1)))
      (τ * (s * k)) (m + 1)
    rw [← h6] at hk2
    have e2 := idem_pow hε m
    have e3 : ε = τ ^ m * (τ * (s * k) ^ (m + 1)) + (p : B) * (w * r0 ^ (N + 1) * k2) := by
      linear_combination -e2 + hk2 + k2 * h6
    refine ⟨τ * (s * k) ^ (m + 1), ι (w * r0 ^ (N + 1) * k2), ?_⟩
    have e4 := congrArg ι e3
    simpa only [map_add, map_mul, map_pow, map_natCast] using e4
  obtain ⟨r1, hr1⟩ := hnear (ι ε) hN
  obtain ⟨e5, he5⟩ := hsat ε r1 hr1
  have h7 : ε = (p : B) * e5 := hinj (by rw [map_mul, map_natCast, he5, hr1])
  have h8 : ∀ k : ℕ, ε = (p : B) ^ k * (e5 ^ k * ε) := by
    intro k
    have e6 := idem_pow hε k
    rw [pow_succ] at e6
    calc ε = ε ^ k * ε := e6.symm
      _ = ((p : B) * e5) ^ k * ε := by rw [← h7]
      _ = (p : B) ^ k * (e5 ^ k * ε) := by ring
  have h9 : ι ε = 0 := hsep (ι ε) fun k => ⟨ι (e5 ^ k * ε), by
    conv_lhs => rw [h8 k]
    simp only [map_mul, map_pow, map_natCast]⟩
  exact hinj (h9.trans (map_zero ι).symm)
end GlobalTheory.HWL.Rational
