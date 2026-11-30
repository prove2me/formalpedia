-- Prove2me | solution 1 for GlobalTheory.SUCentre.centre_acts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:18:16.243707+00:00
-- url     : https://prove2.me/submissions/f8cf6c6b-c5cc-494a-ab8f-5ee60cd9d3e6

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_d7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraCentralAction
import Theorems.hex_52.hex_8b.Thm_GlobalTheory_SUCentre_lowCh_shift_int
import Theorems.hex_ef.hex_f2.Thm_GlobalTheory_SUCentre_scalar_as_torus
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUCentre
namespace GlobalTheory.SUCentre
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (lam : Fin n → ℝ) (m : ℤ), IsParU lam → ∑ a, lam a = (m : ℝ) →
    IsHCS ε (fun a => lam a - (m : ℝ) / n) π' → ∀ z : ℂ, z ^ n = 1 → ∀ v,
    π' (z • (1 : Matrix (Fin n) (Fin n) ℂ)) v = z ^ m • v := by
  intro n hn ε H _ _ π' lam m hpar hsum hHC z hz v
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let a0 : Fin n := ⟨0, hn⟩
  obtain ⟨t, ht, hθsum, hdiag⟩ := scalar_as_torus a0 z hz
  obtain ⟨hirr, _, ⟨S0, hS0, _⟩, _⟩ := hHC
  obtain ⟨hΛsum, _, _, _, ⟨v0, _, hv0, hwt⟩, _⟩ := hS0
  obtain ⟨k, hk⟩ := lowCh_shift_int ε lam hpar ((m : ℝ) / n) a0
  set Λ := lowCh ε (fun a => lam a - (m : ℝ) / n)

  have hscal : ∑ a, Λ a * (if a = a0 then t - n * t else t) = -(n : ℝ) * t * k + t * m := by
    have e : ∀ a : Fin n, Λ a * (if a = a0 then t - n * t else t) = Λ a * t - (if a = a0 then Λ a0 * (n * t) else 0) := by
      intro a; split_ifs with h
      · subst h; ring
      · ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true, ← Finset.sum_mul, hΛsum, zero_mul]
    rw [hk]; field_simp; ring
  have key : π' (z • (1 : Matrix (Fin n) (Fin n) ℂ)) v0 = z ^ m • v0 := by
    rw [hdiag, hwt _ hθsum, hscal]
    congr 1
    have e2 : (((-(n : ℝ) * t * k + t * m : ℝ)) : ℂ) * Complex.I
        = ((-((n : ℤ) * k) : ℤ) : ℂ) * ((t : ℂ) * Complex.I) + ((m : ℤ) : ℂ) * ((t : ℂ) * Complex.I) := by
      push_cast; ring
    rw [e2, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul, ht, _root_.zpow_neg, _root_.zpow_mul, zpow_natCast, hz,
      _root_.one_zpow, inv_one, one_mul]

  have hnorm : ‖z‖ = 1 := by
    have := congrArg norm hz
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp this
  have hzSU : z • (1 : Matrix (Fin n) (Fin n) ℂ) ∈ SUset ε := by
    refine ⟨?_, ?_⟩
    · show (z • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * Jm ε * (z • 1) = Jm ε
      have hc : z * star z = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hnorm]; simp
      rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul, hc, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, det_one, mul_one, hz]
  have hrep := hirr.2.2.1.1.2
  set f : H →L[ℂ] H := π' (z • (1 : Matrix (Fin n) (Fin n) ℂ)) - z ^ m • ContinuousLinearMap.id ℂ H
  have hmem : ∀ w, w ∈ LinearMap.ker (f : H →ₗ[ℂ] H) ↔ π' (z • (1 : Matrix (Fin n) (Fin n) ℂ)) w = z ^ m • w := by
    intro w
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, f, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
  have hclosed : IsClosed ((LinearMap.ker (f : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := ContinuousLinearMap.isClosed_ker f
  have hstab : ∀ g ∈ SUset ε, ∀ w ∈ LinearMap.ker (f : H →ₗ[ℂ] H), π' g w ∈ LinearMap.ker (f : H →ₗ[ℂ] H) := by
    intro g hg w hw
    rw [hmem] at hw ⊢
    have hcomm : z • (1 : Matrix (Fin n) (Fin n) ℂ) * g = g * (z • 1) := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
    have h1 := hrep _ hzSU g hg
    have h2 := hrep g hg _ hzSU
    rw [hcomm] at h1
    calc π' (z • 1) (π' g w) = ((π' (z • 1)).comp (π' g)) w := rfl
      _ = (π' g) (π' (z • 1) w) := by rw [← h1, h2]; rfl
      _ = z ^ m • π' g w := by rw [hw, map_smul]
  rcases hirr.2.2.2.1 (LinearMap.ker (f : H →ₗ[ℂ] H)) hclosed hstab with h | h
  · exact absurd (by rw [← Submodule.mem_bot ℂ, ← h, hmem]; exact key) hv0
  · exact (hmem v).mp (h ▸ Submodule.mem_top)
end GlobalTheory.SUCentre
