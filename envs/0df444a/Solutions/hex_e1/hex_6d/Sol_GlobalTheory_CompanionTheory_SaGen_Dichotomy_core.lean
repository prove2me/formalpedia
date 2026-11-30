-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.Dichotomy.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:57:26.096599+00:00
-- url     : https://prove2.me/submissions/a9ec0da8-f851-4c5a-ac5f-e4d6676b50d9

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFieldOrSplitIdempotent
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.Dichotomy
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
namespace GlobalTheory.CompanionTheory.SaGen.Dichotomy
theorem _root_.solution (s : R →+* R) (T : R) (D : K) (hT : T * T = algebraMap K R D) (hD : D ≠ 0) (h2 : (2 : K) ≠ 0)
    (hsK : ∀ x, s (algebraMap K R x) = algebraMap K R x) (hsT : s T = -T)
    (hspan : ∀ z : R, ∃ x y : K, z = algebraMap K R x + algebraMap K R y * T)
    (hind : ∀ x y : K, algebraMap K R x + algebraMap K R y * T = 0 → x = 0 ∧ y = 0) :
    IsField R ∨ ∃ e : R, e * e = e ∧ e + s e = 1 ∧ e * s e = 0 := by
  by_cases hsq : ∃ t : K, t * t = D
  · obtain ⟨t, ht⟩ := hsq
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hD (by rw [← ht, mul_zero])
    right
    have hw : (algebraMap K R t⁻¹ * T) * (algebraMap K R t⁻¹ * T) = 1 := by
      calc (algebraMap K R t⁻¹ * T) * (algebraMap K R t⁻¹ * T)
          = algebraMap K R t⁻¹ * algebraMap K R t⁻¹ * (T * T) := by ring
        _ = algebraMap K R (t⁻¹ * t⁻¹ * D) := by rw [hT, map_mul, map_mul]
        _ = 1 := by
          have : t⁻¹ * t⁻¹ * D = 1 := by
            rw [← ht]
            field_simp
          rw [this, map_one]
    have hh : algebraMap K R 2⁻¹ * 2 = 1 := by
      have h : algebraMap K R 2 = 2 := map_ofNat _ 2
      rw [← h, ← map_mul, inv_mul_cancel₀ h2, map_one]
    have hs : s (algebraMap K R 2⁻¹ * (1 + algebraMap K R t⁻¹ * T)) =
        algebraMap K R 2⁻¹ * (1 - algebraMap K R t⁻¹ * T) := by
      rw [map_mul, map_add, map_mul, hsK, hsK, hsT, map_one]
      ring
    refine ⟨algebraMap K R 2⁻¹ * (1 + algebraMap K R t⁻¹ * T), ?_, ?_, ?_⟩
    · generalize algebraMap K R t⁻¹ * T = w at hw
      generalize algebraMap K R 2⁻¹ = h at hh
      linear_combination h ^ 2 * hw + h * (1 + w) * hh
    · rw [hs]
      generalize algebraMap K R t⁻¹ * T = w
      generalize algebraMap K R 2⁻¹ = h at hh
      linear_combination hh
    · rw [hs]
      generalize algebraMap K R t⁻¹ * T = w at hw
      generalize algebraMap K R 2⁻¹ = h at hh
      linear_combination (-h ^ 2) * hw
  · left
    have h10 : (1 : R) ≠ 0 := fun h =>
      one_ne_zero (hind 1 0 (by rw [map_one, map_zero, zero_mul, add_zero, h])).1
    refine ⟨⟨1, 0, h10⟩, mul_comm, ?_⟩
    intro z hz
    obtain ⟨x, y, rfl⟩ := hspan z
    have hn : x * x - D * (y * y) ≠ 0 := by
      intro h0
      by_cases hy : y = 0
      · subst hy
        have hx : x = 0 := by simpa using h0
        exact hz (by rw [hx, map_zero, zero_mul, add_zero])
      · refine hsq ⟨x / y, ?_⟩
        field_simp
        linear_combination h0
    refine ⟨algebraMap K R (x * (x * x - D * (y * y))⁻¹) - algebraMap K R (y * (x * x - D * (y * y))⁻¹) * T, ?_⟩
    have hni : algebraMap K R (x * x - D * (y * y)) * algebraMap K R (x * x - D * (y * y))⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hn, map_one]
    have hnn : algebraMap K R (x * x - D * (y * y)) =
        algebraMap K R x * algebraMap K R x - algebraMap K R D * (algebraMap K R y * algebraMap K R y) := by
      simp only [map_sub, map_mul]
    rw [map_mul, map_mul]
    generalize algebraMap K R (x * x - D * (y * y))⁻¹ = N at hni ⊢
    generalize algebraMap K R (x * x - D * (y * y)) = n at hni hnn
    generalize algebraMap K R x = X at hnn ⊢
    generalize algebraMap K R y = Y at hnn ⊢
    generalize algebraMap K R D = D' at hT hnn
    linear_combination (-(Y * Y * N)) * hT + hni - N * hnn
end GlobalTheory.CompanionTheory.SaGen.Dichotomy
