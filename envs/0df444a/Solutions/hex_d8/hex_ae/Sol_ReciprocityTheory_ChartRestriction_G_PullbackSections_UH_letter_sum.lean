-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.letter_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:08.906929+00:00
-- url     : https://prove2.me/submissions/16efe023-1fd4-4465-81d2-11a77557faaa

import Definitions.hex_70.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmD
import Definitions.hex_8f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmE
import Theorems.hex_13.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_relab_injective
import Theorems.hex_07.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_relab_rt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
theorem _root_.solution (c : Coeff l) (σ : c.F →+* ℂ) (hσ : GoodEmb c σ) (Dw : Datum H) {g : ℕ}
    (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)) (Ψ : Finset (E →+* ℂ))
    (hΨ : ∀ τ : E →+* ℂ, τ ∈ Ψ ↔ τ (H.rt : E) = H.rt0)
    (hcm : ∀ τ : E →+* ℂ, τ ∈ Ψ ↔ conjEmb τ ∉ Ψ) (G : (E →+* ℂ) → ℕ → ℝ) :
    ∑ j : Fin g, G (relab c σ (e j).1) (e j).2 =
      ∑ τ ∈ Ψ, ((∑ n ∈ Finset.range Dw.p, G τ n) + ∑ n ∈ Finset.range Dw.q, G (conjEmb τ) n) := by
  classical
  have hrel : ∀ τ : E →+* ℂ, Dw.mult τ = if relab c σ τ ∈ Ψ then Dw.p else Dw.q := by
    intro τ
    unfold Datum.mult
    by_cases h : τ (H.rt : E) = H.rt0
    · rw [if_pos h, if_pos ((hΨ _).mpr ((relab_rt c σ hσ τ).mpr h))]
    · rw [if_neg h, if_neg (fun h' => h ((relab_rt c σ hσ τ).mp ((hΨ _).mp h')))]
  have hinv : ∀ τ : E →+* ℂ, conjEmb (conjEmb τ) = τ := fun τ => RingHom.ext fun x => by simp [conjEmb]
  rw [Equiv.sum_comp e (fun x => G (relab c σ x.1) x.2), Fintype.sum_sigma]
  rw [Finset.sum_congr rfl (fun τ _ => Fin.sum_univ_eq_sum_range (G (relab c σ τ)) (Dw.mult τ))]
  rw [Fintype.sum_bijective (relab c σ) (relab_injective c σ).bijective_of_finite
      (fun τ => ∑ n ∈ Finset.range (Dw.mult τ), G (relab c σ τ) n)
      (fun τ' => ∑ n ∈ Finset.range (if τ' ∈ Ψ then Dw.p else Dw.q), G τ' n)
      (fun τ => by rw [hrel τ])]
  rw [← Finset.sum_add_sum_compl Ψ, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl (fun τ hτ => by rw [if_pos hτ])
  · refine Finset.sum_nbij' conjEmb conjEmb ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact (hcm (conjEmb a)).mpr (by rw [hinv]; exact Finset.mem_compl.mp ha)
    · intro a ha
      exact Finset.mem_compl.mpr ((hcm a).mp ha)
    · intro a _
      exact hinv a
    · intro a _
      exact hinv a
    · intro a ha
      rw [if_neg (Finset.mem_compl.mp ha), hinv]
end ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
