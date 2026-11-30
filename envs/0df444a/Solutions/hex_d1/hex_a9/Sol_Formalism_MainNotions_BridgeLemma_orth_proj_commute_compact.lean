-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.orth_proj_commute_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:41:06.996254+00:00
-- url     : https://prove2.me/submissions/91ffb94a-f81c-4b00-9fc2-4e851ebfde09

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Theorems.hex_75.hex_08.Thm_Formalism_MainNotions_BridgeLemma_orth_proj_mem
import Theorems.hex_ad.hex_d7.Thm_Formalism_MainNotions_BridgeLemma_orth_proj_fix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hrep : IsURepOn (UJset ε) σ)
    {E : H →L[ℂ] H} {S : Submodule ℂ H} (hE : IsOrthProjOnto E S) (hst : IsKStableOn ε σ S)
    (k : Matrix (Fin n) (Fin n) ℂ) (hk : k ∈ Formalism.REAL.Kset ε) : E ∘L σ k = σ k ∘L E := by
  obtain ⟨⟨h1, hmul⟩, hiso, -⟩ := hrep
  have hE' := hE
  obtain ⟨hidem, hsa, hr⟩ := hE'
  have memS : ∀ y, E y ∈ S := fun y => orth_proj_mem hE y
  have fixS : ∀ x ∈ S, E x = x := fun x hx => orth_proj_fix hE hx
  have kill : ∀ u : H, (∀ s ∈ S, ⟪s, u⟫_ℂ = 0) → E u = 0 := by
    intro u hu
    have h2 : ⟪E u, E u⟫_ℂ = 0 := by
      rw [← hsa (E u) u, fixS _ (memS u)]
      exact hu _ (memS u)
    exact inner_self_eq_zero.mp h2
  have KinU : ∀ g ∈ Formalism.REAL.Kset ε, g ∈ UJset ε := by
    intro g hg
    obtain ⟨hu, hc⟩ := hg
    have hu1 : g.conjTranspose * g = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
    show Formalism.REAL.inUJ ε g
    unfold Formalism.REAL.inUJ
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
  have Kstar : ∀ g ∈ Formalism.REAL.Kset ε, g.conjTranspose ∈ Formalism.REAL.Kset ε := by
    intro g hg
    obtain ⟨hu, hc⟩ := hg
    have hu1 : g.conjTranspose * g = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
    have hu2 : g * g.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hu
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact hu1), ?_⟩
    calc g.conjTranspose * Formalism.REAL.Jm ε
        = g.conjTranspose * Formalism.REAL.Jm ε * (g * g.conjTranspose) := by rw [hu2, Matrix.mul_one]
      _ = g.conjTranspose * (Formalism.REAL.Jm ε * g) * g.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = g.conjTranspose * (g * Formalism.REAL.Jm ε) * g.conjTranspose := by rw [← hc]
      _ = g.conjTranspose * g * Formalism.REAL.Jm ε * g.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = Formalism.REAL.Jm ε * g.conjTranspose := by rw [hu1, Matrix.one_mul]
  have hkU : k ∈ UJset ε := KinU k hk
  have hksU : k.conjTranspose ∈ UJset ε := KinU _ (Kstar k hk)
  have hinv : ∀ v, σ k (σ k.conjTranspose v) = v := by
    intro v
    have e1 : k * k.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hk.1
    have h3 := hmul k hkU k.conjTranspose hksU
    rw [e1, h1] at h3
    have h4 := congrArg (fun F : H →L[ℂ] H => F v) h3
    simpa using h4.symm
  have hip : ∀ x y, ⟪σ k x, σ k y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y =>
    LinearIsometry.inner_map_map (⟨(σ k : H →ₗ[ℂ] H), fun v => hiso k hkU v⟩ : H →ₗᵢ[ℂ] H) x y
  have horth : ∀ x, ∀ s ∈ S, ⟪s, σ k (x - E x)⟫_ℂ = 0 := by
    intro x s hs
    have hs2 : σ k.conjTranspose s ∈ S := hst _ (Kstar k hk) s hs
    rw [← hinv s, hip, inner_sub_right, ← hsa, fixS _ hs2, sub_self]
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  have hsplit : σ k x = σ k (E x) + σ k (x - E x) := by
    rw [map_sub]
    abel
  rw [hsplit, map_add, fixS _ (hst k hk _ (memS x)), kill _ (horth x), add_zero]
end Formalism.MainNotions.BridgeLemma
