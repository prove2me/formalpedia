-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.fh_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:51:30.89927+00:00
-- url     : https://prove2.me/submissions/6a47f0fb-35ec-4d63-b78d-f3b22ed4dc99

import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a6.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCB
import Theorems.hex_90.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_Jm_allPos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kcurve_spec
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
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : KG (fun _ : Fin k => true) →* unitary (H →L[ℂ] H))
  (dτ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (H →L[ℂ] H))
  (hder : ∀ X, inK (fun _ : Fin k => true) X → ∀ γ : ℝ → KG (fun _ : Fin k => true),
    (∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) →
      HasDerivAt (fun t => ((τ (γ t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) (dτ X) 0)
  (σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H))
  (hσ : ∀ g : KG (fun _ : Fin k => true), σ (toMK g) = ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
include hder
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (g : KG (fun _ : Fin k => true)) {Y : Matrix (Fin k) (Fin k) ℂ}
    (hY : inK (fun _ : Fin k => true) Y) :
    ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * dτ Y * star ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
      dτ (toMK g * Y * star (toMK g)) := by
  have hJ : Jm (fun _ : Fin k => true) = 1 := fh_Jm_allPos
  obtain ⟨-, hγ, -⟩ := kcurve_spec (fun _ : Fin k => true) hY
  have hKs : toMK g ∈ Formalism.REAL.Kset (fun _ : Fin k => true) := g.2
  have hun : star (toMK g) * toMK g = 1 := Matrix.mem_unitaryGroup_iff'.mp hKs.1
  have hinv : toMK g * toMK g⁻¹ = 1 := by exact Units.mul_inv g.1.1
  have hg : star (toMK g) = toMK g⁻¹ := by
    calc star (toMK g) = star (toMK g) * (toMK g * toMK g⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = toMK g⁻¹ := by rw [← Matrix.mul_assoc, hun, Matrix.one_mul]
  have hc : inK (fun _ : Fin k => true) (toMK g * Y * star (toMK g)) := by
    obtain ⟨h1, -⟩ := hY
    simp only [inG, hJ, Matrix.mul_one, Matrix.one_mul] at h1
    refine ⟨?_, by rw [hJ, Matrix.mul_one, Matrix.one_mul]⟩
    simp only [inG, hJ, Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.add_mul, ← Matrix.mul_add, h1,
      Matrix.mul_zero, Matrix.zero_mul]
  have hδ : ∀ t : ℝ, toMK (g * kcurve (fun _ : Fin k => true) Y t * g⁻¹) =
      NormedSpace.exp ((t : ℂ) • (toMK g * Y * star (toMK g))) := by
    intro t
    have e := Matrix.exp_units_conj g.1.1 ((t : ℂ) • Y)
    calc toMK (g * kcurve (fun _ : Fin k => true) Y t * g⁻¹)
        = toMK g * NormedSpace.exp ((t : ℂ) • Y) * toMK g⁻¹ := by rw [← hγ t]; rfl
      _ = NormedSpace.exp ((t : ℂ) • (toMK g * Y * star (toMK g))) := by
        rw [hg, ← Matrix.smul_mul, ← Matrix.mul_smul]
        exact e.symm
  have hU' : ((τ g⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = star ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
    rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]
  have hd1 := hder _ hc (fun t => g * kcurve (fun _ : Fin k => true) Y t * g⁻¹) hδ
  have h0 := hder Y hY _ hγ
  have heq : (fun t => ((τ (g * kcurve (fun _ : Fin k => true) Y t * g⁻¹) : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) =
      fun t => ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
        ((τ (kcurve (fun _ : Fin k => true) Y t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
        star ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
    funext t
    rw [map_mul, map_mul, ← hU']
    rfl
  have hd2 := (h0.const_mul ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H)).mul_const
    (star ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
  rw [← heq] at hd2
  exact hd2.unique hd1
end ReciprocityTheory.ChartRestriction.DS.HW
