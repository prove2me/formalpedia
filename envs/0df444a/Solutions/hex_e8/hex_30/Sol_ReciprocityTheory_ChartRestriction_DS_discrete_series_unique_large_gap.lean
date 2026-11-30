-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.discrete_series_unique_large_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:59:43.03694+00:00
-- url     : https://prove2.me/submissions/c172e93d-4e34-4517-844a-3fd1dcabdfa3

import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_4b.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_AllSmoothOfKType
import Definitions.hex_2e.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalA
import Definitions.hex_ed.hex_05.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalExists
import Definitions.hex_a4.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DiscreteSeriesUniqueLargeGap
import Theorems.hex_04.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_final_deg_DSUniqG
import Theorems.hex_3a.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_final_cayley_facts
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_final_conj_mem
import Theorems.hex_14.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_final_c_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution :
    ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ), Formalism.QuantumDeterminants.IsHCParam lam →
      ∀ h : ℝ, Formalism.QuantumDeterminants.GapAtLeast ε lam h →
        ((2 * r + k + 1 : ℕ) : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)), Formalism.MainNotions.S.IsDSHpk k r ε lam σ →
      ∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
        (σ' : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H' →L[ℂ] H')), Formalism.MainNotions.S.IsDSHpk k r ε lam σ' →
      ∃ U : H ≃ₗᵢ[ℂ] H', ∀ g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ∀ x, U (σ g x) = σ' g (U x) := by
  intro k r ε lam hHC h hgap hbd H _ _ _ σ hσ H' _ _ _ σ' hσ'
  obtain ⟨P, hP, hds⟩ := hσ
  obtain ⟨P', hP', hds'⟩ := hσ'
  obtain ⟨U, hU⟩ := final_deg_DSUniqG (2 * r + k + 1) ε lam H H' (fun g => σ (P⁻¹ * g * P))
    (fun g => σ' (P'⁻¹ * g * P')) hHC hds hds' h hgap hbd
  obtain ⟨h1, h2, h3, -⟩ := final_cayley_facts hP
  obtain ⟨h1', h2', h3', -⟩ := final_cayley_facts hP'
  have kP : ∀ X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ, Pᴴ * (P * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have kP' : ∀ X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ, P'ᴴ * (P' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h1', Matrix.one_mul]
  have hU' : ∀ g ∈ Formalism.MainNotions.S.UJset ε, ∀ x : H, U (σ (P⁻¹ * g * P) x) = σ' (P'⁻¹ * g * P') (U x) := hU
  have hrep : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) (fun g => σ' (P'⁻¹ * g * P')) := hds'.2.2.1
  have hmul : ∀ a ∈ Formalism.MainNotions.S.UJset ε, ∀ b ∈ Formalism.MainNotions.S.UJset ε, ∀ y : H',
      σ' (P'⁻¹ * (a * b) * P') y = σ' (P'⁻¹ * a * P') (σ' (P'⁻¹ * b * P') y) := by
    intro a ha b hb y
    exact congrArg (fun T : H' →L[ℂ] H' => T y) (hrep.1.2 a ha b hb)
  have hnorm : ∀ a ∈ Formalism.MainNotions.S.UJset ε, ∀ y : H', ‖σ' (P'⁻¹ * a * P') y‖ = ‖y‖ := hrep.2.1
  have hone : σ' 1 = 1 := by
    have h0 : σ' (P'⁻¹ * 1 * P') = 1 := hrep.1.1
    rwa [Matrix.mul_one, h3', h1'] at h0
  have hc : P' * Pᴴ ∈ Formalism.MainNotions.S.UJset ε := final_c_mem hP hP'
  have hci : P * P'ᴴ ∈ Formalism.MainNotions.S.UJset ε := final_c_mem hP' hP
  let f : H' →ₗᵢ[ℂ] H' :=
    { toLinearMap := (σ' (P'⁻¹ * (P' * Pᴴ) * P')).toLinearMap
      norm_map' := hnorm _ hc }
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨σ' (P'⁻¹ * (P * P'ᴴ) * P') y, ?_⟩
    show σ' (P'⁻¹ * (P' * Pᴴ) * P') (σ' (P'⁻¹ * (P * P'ᴴ) * P') y) = y
    rw [← hmul _ hc _ hci]
    have e : P'⁻¹ * (P' * Pᴴ * (P * P'ᴴ)) * P' = 1 := by
      rw [h3']
      simp only [Matrix.mul_assoc, kP, kP', h1, h1', Matrix.mul_one]
    rw [e, hone]
    rfl
  refine ⟨U.trans (LinearIsometryEquiv.ofSurjective f hsurj), ?_⟩
  intro g hg x
  show σ' (P'⁻¹ * (P' * Pᴴ) * P') (U (σ g x)) = σ' g (σ' (P'⁻¹ * (P' * Pᴴ) * P') (U x))
  have hgP : P * g * Pᴴ ∈ Formalism.MainNotions.S.UJset ε := final_conj_mem hP hg
  have hgP' : P' * g * P'ᴴ ∈ Formalism.MainNotions.S.UJset ε := final_conj_mem hP' hg
  have eσ : σ g = σ (P⁻¹ * (P * g * Pᴴ) * P) := by
    congr 1
    rw [h3]
    simp only [Matrix.mul_assoc, kP, h1, Matrix.mul_one]
  have eσ' : σ' g = σ' (P'⁻¹ * (P' * g * P'ᴴ) * P') := by
    congr 1
    rw [h3']
    simp only [Matrix.mul_assoc, kP', h1', Matrix.mul_one]
  have e2 : (P' * Pᴴ) * (P * g * Pᴴ) = (P' * g * P'ᴴ) * (P' * Pᴴ) := by
    simp only [Matrix.mul_assoc, kP, kP']
  rw [eσ, hU' _ hgP, eσ', ← hmul _ hc _ hgP, ← hmul _ hgP' _ hc, e2]
end ReciprocityTheory.ChartRestriction.DS
