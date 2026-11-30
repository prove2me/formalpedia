-- Prove2me | solution 1 for GlobalTheory.MaxCusp.fj_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:27:25.211376+00:00
-- url     : https://prove2.me/submissions/eb5b3993-45a8-4a5c-8593-fcfc81c606c2

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Theorems.hex_d8.hex_66.Thm_GlobalTheory_MaxCusp_herm_comb_self
import Theorems.hex_9e.hex_9e.Thm_GlobalTheory_MaxCusp_form_comp_eq_iff
import Theorems.hex_c0.hex_aa.Thm_GlobalTheory_MaxCusp_exists_fz_eq
import Theorems.hex_d9.hex_4a.Thm_GlobalTheory_MaxCusp_fz_of_not
import Theorems.hex_75.hex_78.Thm_GlobalTheory_MaxCusp_orb_periodic
import Theorems.hex_29.hex_f7.Thm_GlobalTheory_MaxCusp_continuous_orb
import Theorems.hex_2d.hex_f9.Thm_GlobalTheory_MaxCusp_orb_add_lineMap
import Theorems.hex_7a.hex_63.Thm_GlobalTheory_MaxCusp_orb_fj
import Theorems.hex_2b.hex_f8.Thm_GlobalTheory_MaxCusp_LZ_periodic
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_MaxCusp_Zb_dom
import Theorems.hex_4f.hex_54.Thm_GlobalTheory_MaxCusp_exists_form_eq
import Theorems.hex_e0.hex_c6.Thm_GlobalTheory_MaxCusp_isFreqZ_iff
import Theorems.hex_33.hex_e4.Thm_GlobalTheory_TorusFourier_integral_span_iff
import Theorems.hex_2e.hex_08.Thm_GlobalTheory_TorusFourier_partialCoeff_spec_cube
import Theorems.hex_29.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_FD_DataX_LZ_periodic
import Theorems.hex_d7.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_Zb_dom
import Theorems.hex_0f.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCubeVolume_Zb_dom
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1c.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeCountable_fd_exists
import Theorems.hex_aa.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_sec_periodic
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : DataX E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (hP : X.IsSec la P)
  (hχ : ∀ γ ∈ X.Γ, (∀ v ∈ X.Λ, ∃ y ∈ X.Λ,
    Matrix.mulVec (γ : Matrix (Fin r) (Fin r) E) v - v = (X.g : E) • y) → X.χ la γ = 1)
include hP hχ
namespace GlobalTheory.MaxCusp
theorem _root_.solution {u : Fin d → Fin r → E} (hu : ∀ i k, herm X.Gm (u i) (u k) = 0)
    (hmem : ∀ i, u i ∈ X.Λ) {a : Fin d → E} (ha : ∑ i, a i • u i ∈ X.Λ) (ν : X.Ψ → ℝ)
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    (∀ χ, fz X.toData u X.g χ (X.fj la (∑ i, a i • u i) ν P) x =
      if ∀ τ, (chiAt X.toData χ (embC X.toData a) τ).re = ν τ then fz X.toData u X.g χ P x
      else 0) ∧
    ((∀ b, IsHerm b → X.fj la (∑ i, a i • u i) ν P (Zb X.toData u b x) = 0) ↔
      ∀ χ, IsHerm χ → IsFreqZ X.toData X.g χ →
        (∀ τ, (chiAt X.toData χ (embC X.toData a) τ).re = ν τ) → fz X.toData u X.g χ P x = 0) := by
  obtain ⟨e, he, hfz⟩ := exists_fz_eq (d := d) X.toData X.g_pos
  obtain ⟨-, hD, h0, h1⟩ := (PeriodLatticeCountable.fd_exists X.toData la).choose_spec
  have hp := orb_periodic X.toData hu (LZ_periodic X u hu hmem la P hP hχ) hx
  rw [← he] at hp
  obtain ⟨H₁, H₂, -⟩ := partialCoeff_spec_cube e hD h0.ne' h1.ne (lineMap X.toData (embC X.toData a))
    (continuous_orb X.toData hu hP.1.continuousOn hx)
    (fun i => hp _ (Submodule.subset_span ⟨i, rfl⟩)) (fun l hl b => by
      rw [orb_add_lineMap X.toData hu]
      exact TransvectionPeriodicity.sec_periodic X.toData la P hP ha (herm_comb_self hu a) hl _
        (Zb_dom X.toData u hu _ b.2 hx))
  have hfreq : ∀ χ, IsFreqZ X.toData X.g χ ↔ ∀ i, ∃ k : ℤ, form X.toData χ (e i) = k := fun χ => by
    rw [isFreqZ_iff, ← he, integral_span_iff]
  by_cases hν : ∀ p ∈ X.periods la, ∃ k : ℤ, nuForm X.toData ν p = k
  · obtain ⟨-, -, A, B⟩ := H₁ _ hν
    rw [← orb_fj X.toData hu la a hν] at A B
    refine ⟨fun χ => ?_, ?_⟩
    · by_cases h : IsHerm χ ∧ IsFreqZ X.toData X.g χ
      · rw [hfz u χ h.1 h.2, hfz u χ h.1 h.2, A _ ((hfreq χ).1 h.2)]
        simp only [form_comp_eq_iff]
      · simp [fz_of_not X.toData h]
    · have : (∀ b, IsHerm b → X.fj la (∑ i, a i • u i) ν P (Zb X.toData u b x) = 0) ↔
          orb X.toData u (X.fj la (∑ i, a i • u i) ν P) x = 0 :=
        ⟨fun h => funext fun b => h b.1 b.2, fun h b hb => congrFun h ⟨b, hb⟩⟩
      rw [this, B]
      constructor
      · intro h χ h1 h2 h3
        rw [hfz u χ h1 h2]
        exact h _ ((hfreq χ).1 h2) ((form_comp_eq_iff _ _ _ _).2 h3)
      · intro h φ h2 h3
        obtain ⟨χ, h1, rfl⟩ := exists_form_eq X.toData φ
        rw [← hfz u χ h1 ((hfreq χ).2 h2)]
        exact h χ h1 ((hfreq χ).2 h2) ((form_comp_eq_iff _ _ _ _).1 h3)
  · have hfj : X.fj la (∑ i, a i • u i) ν P = fun _ => 0 := funext fun y => by
      have hν' : ¬ ∀ p ∈ X.periods la, ∃ k : ℤ, 2 * ∑ τ, ν τ * p τ = k := hν
      rw [Data.fj, if_neg hν']
    have hz : ∀ χ, IsHerm χ → IsFreqZ X.toData X.g χ →
        (∀ τ, (chiAt X.toData χ (embC X.toData a) τ).re = ν τ) → fz X.toData u X.g χ P x = 0 := by
      intro χ h1 h2 h3
      rw [hfz u χ h1 h2]
      refine H₂ _ ((hfreq χ).1 h2) fun h => hν fun p hp => ?_
      rw [← (form_comp_eq_iff _ _ _ _).2 h3]
      exact h p hp
    refine ⟨fun χ => ?_, ⟨fun _ => hz, fun _ b _ => by rw [hfj]⟩⟩
    by_cases h : IsHerm χ ∧ IsFreqZ X.toData X.g χ
    · rw [hfj, hfz u χ h.1 h.2]
      have : cubeCoeff e (orb X.toData u (fun _ => 0) x) (form X.toData χ) = 0 := by
        simp [cubeCoeff, orb]
      rw [this]
      split_ifs with h3
      · exact (hz χ h.1 h.2 h3).symm
      · rfl
    · simp [fz_of_not X.toData h]
end GlobalTheory.MaxCusp
