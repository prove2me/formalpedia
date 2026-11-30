-- Prove2me | solution 1 for GlobalTheory.Cyc.TwistLift.lift_of_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:32:10.991202+00:00
-- url     : https://prove2.me/submissions/873da46f-baf6-441e-8fe7-c5d9028d1ce7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GalExtCContinuous
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCycCycChar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValInt
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Theorems.hex_3a.hex_24.Thm_GlobalTheory_Cyc_TwistLift_continuous_iff_coe
import Theorems.hex_06.hex_59.Thm_GlobalTheory_Cyc_TwistLift_exists_rep
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open ReciprocityTheory.Gal Filter Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
namespace GlobalTheory.Cyc.TwistLift
theorem _root_.solution (ψ : G →* ℤ_[l]ˣ) (hψ : Continuous fun g => (ψ g : ℤ_[l])) (N : ℕ)
    (H : ∀ d ∈ Z2 (charRep ψ), ∃ b : G → ℤ_[l], Continuous b ∧
      ∀ p, d1 (charRep ψ) b p = (l : ℤ_[l]) ^ N * d p) (c : G → ℚ_[l])
    (hc : ∀ σ τ, ‖c (σ * τ) - c σ - ((ψ σ : ℤ_[l]) : ℚ_[l]) * c τ‖ ≤ 1)
    (hloc : ∀ σ, ∀ᶠ τ in 𝓝 σ, ‖c τ - c σ‖ ≤ 1) :
    ∃ z : G → ℚ_[l], Continuous z ∧ (∀ σ τ, z (σ * τ) = z σ + ((ψ σ : ℤ_[l]) : ℚ_[l]) * z τ) ∧
      ∀ σ, ‖z σ - (l : ℚ_[l]) ^ N * c σ‖ ≤ 1 := by
  obtain ⟨rep, hr1, hr2⟩ := exists_rep (l := l)
  have hadd : ∀ x y : ℚ_[l], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun x y hx hy =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  have hmul : ∀ (x : ℤ_[l]) (y : ℚ_[l]), ‖y‖ ≤ 1 → ‖(x : ℚ_[l]) * y‖ ≤ 1 := fun x y hy => by
    rw [norm_mul]; exact mul_le_one₀ x.2 (norm_nonneg _) hy
  set c' : G → ℚ_[l] := fun σ => rep (c σ) with hc'
  have hcont : Continuous c' := by
    rw [continuous_iff_continuousAt]
    intro σ
    refine (continuousAt_const (y := c' σ)).congr ?_
    filter_upwards [hloc σ] with τ hτ
    exact (hr2 _ _ hτ).symm
  have hψ' : Continuous fun g => ((ψ g : ℤ_[l]) : ℚ_[l]) :=
    PadicInt.isOpenEmbedding_coe.continuous.comp hψ
  have hint : ∀ p : G × G,
      ‖((ψ p.1 : ℤ_[l]) : ℚ_[l]) * c' p.2 - c' (p.1 * p.2) + c' p.1‖ ≤ 1 := by
    rintro ⟨σ, τ⟩
    have e : ((ψ σ : ℤ_[l]) : ℚ_[l]) * c' τ - c' (σ * τ) + c' σ =
        -(c (σ * τ) - c σ - ((ψ σ : ℤ_[l]) : ℚ_[l]) * c τ) +
          (((ψ σ : ℤ_[l]) : ℚ_[l]) * (c' τ - c τ) + (-(c' (σ * τ) - c (σ * τ)) + (c' σ - c σ))) := by
      ring
    dsimp only
    rw [e]
    refine hadd _ _ (by rw [norm_neg]; exact hc σ τ) (hadd _ _ (hmul _ _ (hr1 _))
      (hadd _ _ (by rw [norm_neg]; exact hr1 _) (hr1 _)))
  let d : G × G → ℤ_[l] := fun p => ⟨_, hint p⟩
  have hdv : ∀ σ τ, ((d (σ, τ) : ℤ_[l]) : ℚ_[l]) =
      ((ψ σ : ℤ_[l]) : ℚ_[l]) * c' τ - c' (σ * τ) + c' σ := fun _ _ => rfl
  have hd : d ∈ Z2 (charRep ψ) := by
    refine ⟨?_, fun g h k => ?_⟩
    · rw [continuous_iff_coe]
      exact (((hψ'.comp continuous_fst).mul (hcont.comp continuous_snd)).sub
        (hcont.comp continuous_mul)).add (hcont.comp continuous_fst)
    · apply Subtype.ext
      rw [charRep_apply]
      push_cast
      simp only [hdv, map_mul, Units.val_mul, PadicInt.coe_mul, mul_assoc]
      ring
  obtain ⟨b, hb, hbd⟩ := H d hd
  refine ⟨fun σ => (l : ℚ_[l]) ^ N * c' σ - (b σ : ℚ_[l]),
    (continuous_const.mul hcont).sub (PadicInt.isOpenEmbedding_coe.continuous.comp hb),
    fun σ τ => ?_, fun σ => ?_⟩
  · have h1 := congrArg (fun x : ℤ_[l] => (x : ℚ_[l])) (hbd (σ, τ))
    simp only [d1_apply, charRep_apply] at h1
    push_cast at h1
    rw [hdv] at h1
    linear_combination h1
  · have e : (l : ℚ_[l]) ^ N * c' σ - (b σ : ℚ_[l]) - (l : ℚ_[l]) ^ N * c σ =
        (((l : ℤ_[l]) ^ N : ℤ_[l]) : ℚ_[l]) * (c' σ - c σ) + ((-b σ : ℤ_[l]) : ℚ_[l]) := by
      push_cast; ring
    dsimp only
    rw [e]
    exact hadd _ _ (hmul _ _ (hr1 _)) (-b σ).2
end GlobalTheory.Cyc.TwistLift
