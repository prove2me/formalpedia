-- Prove2me | solution 1 for MitigateSupplyRisk.Improvement.corollary_2a
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:03.148943+00:00
-- url     : https://prove2.me/submissions/2d9b0ad0-e688-4760-accc-e880da4e757f

import Mathlib
import Definitions.hex_66.hex_91.Def_MitigateSupplyRisk_Improvement_Model
import Definitions.hex_67.hex_dd.Def_MitigateSupplyRisk_Improvement_FirstStage

open MeasureTheory ProbabilityTheory Set MitigateSupplyRisk.Improvement

set_option autoImplicit false

theorem solution (M : Model) (I : Effort) (hM : M.Assumptions) (hI : I.Assumptions)
    (m₁ m₂ : ℝ) (hm₁ : 0 ≤ m₁) (hm : m₁ ≤ m₂) (a₁ a₂ : ℝ)
    (ha₁ : a₁ ∈ Ici I.a0) (h₁ : IsMaxOn (Pi1 M { I with m := m₁ }) (Ici I.a0) a₁)
    (ha₂ : a₂ ∈ Ici I.a0) (h₂ : IsMaxOn (Pi1 M { I with m := m₂ }) (Ici I.a0) a₂) :
    IsMaxOn (Pi1 M { I with m := m₁ }) (Ici I.a0) (max a₁ a₂) ∧
    IsMaxOn (Pi1 M { I with m := m₂ }) (Ici I.a0) (min a₁ a₂) := by
  rcases le_total a₁ a₂ with ha | ha
  · have hz : I.z a₁ ≤ I.z a₂ := hI.z_mono ha₁ ha₂ ha
    have h12 : Pi1 M { I with m := m₁ } a₂ ≤ Pi1 M { I with m := m₁ } a₁ := h₁ ha₂
    have h21 : Pi1 M { I with m := m₂ } a₁ ≤ Pi1 M { I with m := m₂ } a₂ := h₂ ha₁
    have hp : 0 ≤ (m₂ - m₁) * (I.z a₂ - I.z a₁) :=
      mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hz)
    have hab : Pi1 M { I with m := m₁ } a₁ ≤ Pi1 M { I with m := m₁ } a₂ := by
      dsimp only [Pi1] at h12 h21 ⊢
      nlinarith only [h12, h21, hp]
    have hba : Pi1 M { I with m := m₂ } a₂ ≤ Pi1 M { I with m := m₂ } a₁ := by
      dsimp only [Pi1] at h12 h21 ⊢
      nlinarith only [h12, h21, hp]
    rw [max_eq_right ha, min_eq_left ha]
    exact ⟨fun a ha' => (h₁ ha').trans hab, fun a ha' => (h₂ ha').trans hba⟩
  · simpa only [max_eq_left ha, min_eq_right ha] using And.intro h₁ h₂
