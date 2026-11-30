-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.data_form_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:27:14.945138+00:00
-- url     : https://prove2.me/submissions/647b687e-7955-4c76-9450-83122d6463bd

import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_24.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsAdm
import Definitions.hex_c4.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchurA
import Definitions.hex_8f.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DataGenSubIrred
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3a.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_gap_at_noncompact_weight
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_rorth_apply_mem_genSub
import Theorems.hex_0c.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_rorth_le_genSub
import Theorems.hex_52.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_schA_adjSign_sq
import Theorems.hex_18.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_schA_genSub_le
import Theorems.hex_08.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_schA_riesz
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
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] {lam₁ : Fin n → ℝ}
  {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {D₁ : Submodule ℂ H₁}
  {E₁ : Fin n → Fin n → Module.End ℂ D₁} {V₁ : Submodule ℂ D₁}
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] {lam₂ : Fin n → ℝ}
  {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)} {D₂ : Submodule ℂ H₂}
  {E₂ : Fin n → Fin n → Module.End ℂ D₂} {V₂ : Submodule ℂ D₂}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hgap₁ : StdGap ε lam₁)
    (hσ₁ : IsURepOn (UJset ε) σ₁) (hD₁ : IsDerivedOn ε σ₁ D₁ E₁) (hV₁ : IsKIrrHW ε E₁ (lowK ε lam₁) V₁)
    (hc₁ : ∀ v ∈ V₁, casimir E₁ v = (casVal lam₁ : ℂ) • v)
    (hVK₁ : ∀ k ∈ Kset ε, ∀ v ∈ V₁, ∃ w ∈ V₁, (w : H₁) = σ₁ k v)
    (hgap₂ : StdGap ε lam₂)
    (hσ₂ : IsURepOn (UJset ε) σ₂) (hD₂ : IsDerivedOn ε σ₂ D₂ E₂) (hV₂ : IsKIrrHW ε E₂ (lowK ε lam₂) V₂)
    (hc₂ : ∀ v ∈ V₂, casimir E₂ v = (casVal lam₂ : ℂ) • v)
    (hVK₂ : ∀ k ∈ Kset ε, ∀ v ∈ V₂, ∃ w ∈ V₂, (w : H₂) = σ₂ k v)
    (hne : lam₁ ≠ lam₂) (b : D₁ →ₗ⋆[ℂ] D₂ →ₗ[ℂ] ℂ)
    (hbE : ∀ a c, ∀ x ∈ genSub E₁ V₁, ∀ y ∈ genSub E₂ V₂, b (E₁ a c x) y = adjSign ε a c * b x (E₂ c a y))
    (hbK : ∀ k ∈ Kset ε, ∀ x ∈ genSub E₁ V₁, ∀ y ∈ genSub E₂ V₂, ∀ x' ∈ genSub E₁ V₁, ∀ y' ∈ genSub E₂ V₂,
      (x' : H₁) = σ₁ k x → (y' : H₂) = σ₂ k y → b x' y' = b x y) :
    ∀ x ∈ genSub E₁ V₁, ∀ y ∈ genSub E₂ V₂, b x y = 0 := by
  have hE₁ := hD₁.glRep
  have hU₁ := isInfUnitary_of_isDerivedOn hσ₁ hD₁
  have hE₂ := hD₂.glRep
  have hU₂ := isInfUnitary_of_isDerivedOn hσ₂ hD₂
  obtain ⟨w₁, hw₁V, hw₁0, hw₁⟩ := hV₁.2.2.2
  obtain ⟨w₂, hw₂V, hw₂0, hw₂⟩ := hV₂.2.2.2
  have hw₁G : w₁ ∈ genSub E₁ V₁ := rorth_le_genSub hw₁V
  have hw₂G : w₂ ∈ genSub E₂ V₂ := rorth_le_genSub hw₂V
  have hsg : ∀ a b', ε a = ε b' → adjSign ε a b' = 1 := fun a b' h => by simp [adjSign, h]
  let X₁ : Submodule ℂ D₁ :=
    { carrier := {x | x ∈ genSub E₁ V₁ ∧ ∀ y ∈ genSub E₂ V₂, b x y = 0}
      add_mem' := fun {x x'} hx hx' => ⟨(genSub E₁ V₁).add_mem hx.1 hx'.1, fun y hy => by
        rw [map_add, LinearMap.add_apply, hx.2 y hy, hx'.2 y hy, add_zero]⟩
      zero_mem' := ⟨(genSub E₁ V₁).zero_mem, fun y _ => by simp⟩
      smul_mem' := fun r x hx => ⟨(genSub E₁ V₁).smul_mem r hx.1, fun y hy => by
        rw [map_smulₛₗ, LinearMap.smul_apply, hx.2 y hy, smul_zero]⟩ }
  let X₂ : Submodule ℂ D₂ :=
    { carrier := {y | y ∈ genSub E₂ V₂ ∧ ∀ x ∈ genSub E₁ V₁, b x y = 0}
      add_mem' := fun {y y'} hy hy' => ⟨(genSub E₂ V₂).add_mem hy.1 hy'.1, fun x hx => by
        rw [map_add, hy.2 x hx, hy'.2 x hx, add_zero]⟩
      zero_mem' := ⟨(genSub E₂ V₂).zero_mem, fun x _ => by simp⟩
      smul_mem' := fun r y hy => ⟨(genSub E₂ V₂).smul_mem r hy.1, fun x hx => by
        rw [map_smul, hy.2 x hx, smul_zero]⟩ }
  have hX₁ : ∀ a c, ∀ x ∈ X₁, E₁ a c x ∈ X₁ := fun a c x hx =>
    ⟨rorth_apply_mem_genSub a c hx.1, fun y hy => by
      rw [hbE a c x hx.1 y hy, hx.2 _ (rorth_apply_mem_genSub c a hy), mul_zero]⟩
  have hX₂ : ∀ a c, ∀ y ∈ X₂, E₂ a c y ∈ X₂ := fun a c y hy =>
    ⟨rorth_apply_mem_genSub a c hy.1, fun x hx => by
      have h := hbE c a x hx y hy.1
      rw [hy.2 _ (rorth_apply_mem_genSub c a hx)] at h
      calc b x (E₂ a c y) = (adjSign ε c a * adjSign ε c a) * b x (E₂ a c y) := by
            rw [schA_adjSign_sq, one_mul]
        _ = adjSign ε c a * (adjSign ε c a * b x (E₂ a c y)) := by ring
        _ = 0 := by rw [← h, mul_zero]⟩
  by_cases hL : ∀ y ∈ genSub E₂ V₂, b w₁ y = 0
  · have hle := schA_genSub_le hV₁ X₁ hX₁ hw₁V ⟨hw₁G, hL⟩ hw₁0
    exact fun x hx y hy => (hle hx).2 y hy
  by_cases hR : ∀ x ∈ genSub E₁ V₁, b x w₂ = 0
  · have hle := schA_genSub_le hV₂ X₂ hX₂ hw₂V ⟨hw₂G, hR⟩ hw₂0
    exact fun x hx y hy => (hle hy).2 x hx
  exfalso
  push Not at hL hR
  obtain ⟨y₀, hy₀, hby⟩ := hL
  obtain ⟨x₀, hx₀, hbx⟩ := hR
  have hfd₂ : ∀ a, ∀ y ∈ genSub E₂ V₂, b w₁ (E₂ a a y) = (lowK ε lam₁ a : ℂ) * b w₁ y := by
    intro a y hy
    have h1 := hbE a a w₁ hw₁G y hy
    simp only [hw₁.1 a, adjSign, if_true, one_mul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      Complex.conj_ofReal] at h1
    exact h1.symm
  have hfl₂ : ∀ a b', a < b' → ε a = ε b' → ∀ y ∈ genSub E₂ V₂, b w₁ (E₂ b' a y) = 0 := by
    intro a b' hab h y hy
    have h1 := hbE a b' w₁ hw₁G y hy
    rw [hw₁.2 a b' hab h, map_zero, LinearMap.zero_apply, hsg a b' h, one_mul] at h1
    exact h1.symm
  obtain ⟨u₂, hu₂G, hu₂, hu₂y, -⟩ := schA_riesz hE₂ hU₂ hV₂.1 hV₂.2.1 (genSub E₂ V₂) le_rfl
    (fun a b' _ x hx => rorth_apply_mem_genSub a b' hx) (b w₁) (lowK ε lam₁) hfd₂ hfl₂ hy₀
  have hu₂0 : u₂ ≠ 0 := by
    rintro rfl
    rw [inner_zero_left] at hu₂y
    exact hby hu₂y.symm
  let g : D₁ →ₗ[ℂ] ℂ :=
    { toFun := fun x => starRingEnd ℂ (b x w₂)
      map_add' := fun x x' => by simp
      map_smul' := fun r x => by simp }
  have hgapp : ∀ x, g x = starRingEnd ℂ (b x w₂) := fun _ => rfl
  have hfd₁ : ∀ a, ∀ x ∈ genSub E₁ V₁, g (E₁ a a x) = (lowK ε lam₂ a : ℂ) * g x := by
    intro a x hx
    have h1 := hbE a a x hx w₂ hw₂G
    simp only [hw₂.1 a, adjSign, if_true, one_mul, map_smul, smul_eq_mul] at h1
    rw [hgapp, hgapp, h1, map_mul, Complex.conj_ofReal]
  have hfl₁ : ∀ a b', a < b' → ε a = ε b' → ∀ x ∈ genSub E₁ V₁, g (E₁ b' a x) = 0 := by
    intro a b' hab h x hx
    have h1 := hbE b' a x hx w₂ hw₂G
    rw [hw₂.2 a b' hab h, map_zero, mul_zero] at h1
    rw [hgapp, h1, map_zero]
  obtain ⟨u₁, hu₁G, hu₁, hu₁x, -⟩ := schA_riesz hE₁ hU₁ hV₁.1 hV₁.2.1 (genSub E₁ V₁) le_rfl
    (fun a b' _ x hx => rorth_apply_mem_genSub a b' hx) g (lowK ε lam₂) hfd₁ hfl₁ hx₀
  have hu₁0 : u₁ ≠ 0 := by
    rintro rfl
    rw [inner_zero_left, hgapp] at hu₁x
    exact hbx (by simpa using hu₁x.symm)
  have hΛ : lowK ε lam₁ ≠ lowK ε lam₂ := by
    intro h
    apply hne
    funext a
    have := congrFun h a
    simp only [lowK, Pi.add_apply, Pi.sub_apply] at this
    linarith
  obtain ⟨hmono₁, h₁, hh₁, hbig₁⟩ := hgap₁
  obtain ⟨hmono₂, h₂, hh₂, hbig₂⟩ := hgap₂
  obtain ⟨j₂, -, hpos₂, hle₂⟩ := casimir_gap_at_noncompact_weight hE₂ hU₂ hV₂ hc₂ hmono₂ hh₂ hbig₂ hu₂G hu₂0 hu₂ hΛ
  obtain ⟨j₁, -, hpos₁, hle₁⟩ := casimir_gap_at_noncompact_weight hE₁ hU₁ hV₁ hc₁ hmono₁ hh₁ hbig₁ hu₁G hu₁0 hu₁ hΛ.symm
  have p₁ : 0 < 2 * ((j₁ : ℝ) + 1) * (h₁ - n + 1) := mul_pos (by positivity) hpos₁
  have p₂ : 0 < 2 * ((j₂ : ℝ) + 1) * (h₂ - n + 1) := mul_pos (by positivity) hpos₂
  linarith
end ReciprocityTheory.ChartRestriction.DS
