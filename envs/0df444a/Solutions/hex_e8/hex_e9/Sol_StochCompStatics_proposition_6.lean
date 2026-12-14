-- Prove2me | solution 1 for StochCompStatics.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:58.093954+00:00
-- url     : https://prove2.me/submissions/63145b17-7cb3-4ce9-baa1-36f60d2a1c58

import Mathlib
import Definitions.hex_b6.hex_83.Def_Supermodularity_Monotonicity_IncreasingDifferencesOn
import Definitions.hex_2d.hex_1c.Def_StochCompStatics_Model

open StochCompStatics Supermodularity.Monotonicity

theorem solution {S : Type*} [PartialOrder S] {E : Type*} [PartialOrder E] (A : Set ℝ)
    (Γ : S → Set ℝ) (φ : S → ℝ → E → ℝ) (hΓA : ∀ s, Γ s ⊆ A) (hasc : IsAscending Γ)
    (hsa : ∀ e, IncreasingDifferencesOn (fun s a => φ s a e) (Set.univ ×ˢ A))
    (hse : ∀ a ∈ A, IncreasingDifferencesOn (fun s e => φ s a e) Set.univ)
    (hae : ∀ s, IncreasingDifferencesOn (fun a e => φ s a e) (A ×ˢ Set.univ))
    (hmax : ∀ s e, ∃ a ∈ Γ s, IsGreatest ((fun b => φ s b e) '' Γ s) (φ s a e)) :
    IncreasingDifferencesOn (fun s e => sSup ((fun a => φ s a e) '' Γ s)) Set.univ := by
  intro e e' he s _ t _ hst
  obtain ⟨a, ha, hma⟩ := hmax s e'
  obtain ⟨b, hb, hmb⟩ := hmax t e
  obtain ⟨c, _, hmc⟩ := hmax s e
  obtain ⟨d, _, hmd⟩ := hmax t e'
  simp only [hma.csSup_eq, hmb.csSup_eq, hmc.csSup_eq, hmd.csSup_eq]
  have haA := hΓA s ha
  have hbA := hΓA t hb
  have hstate : φ s a e' - φ s a e ≤ φ t a e' - φ t a e :=
    hse a haA he (by simp) (by simp) hst
  rcases le_or_gt a b with hab | hba
  · have haction : φ t a e' - φ t a e ≤ φ t b e' - φ t b e :=
      hae t he (by simp [haA]) (by simp [hbA]) hab
    have hlo : φ s a e ≤ φ s c e := hmc.2 ⟨a, ha, rfl⟩
    have hhi : φ t b e' ≤ φ t d e' := hmd.2 ⟨b, hb, rfl⟩
    linarith only [hstate, haction, hlo, hhi]
  · obtain ⟨hbs, hat⟩ := hasc hst ha hb
    rw [inf_eq_right.mpr hba.le] at hbs
    rw [sup_eq_left.mpr hba.le] at hat
    have hswap : φ s a e - φ s b e ≤ φ t a e - φ t b e :=
      hsa e hba (by simp [haA, hbA]) (by simp [haA, hbA]) hst
    have hlo : φ s b e ≤ φ s c e := hmc.2 ⟨b, hbs, rfl⟩
    have hhi : φ t a e' ≤ φ t d e' := hmd.2 ⟨a, hat, rfl⟩
    linarith only [hstate, hswap, hlo, hhi]
