-- Prove2me | solution 1 for Noba2021.Bridges.barrierTimeZeroClip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:51:13.234077+00:00
-- url     : https://prove2.me/submissions/5f32533e-fdcd-43a7-871f-48d7a4dd8d97

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3a.hex_40.Thm_Noba2021_Bridges_initialRegulatorAtom
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a x : ℝ) (π : Policy Ω)
    (h : IsBarrier M a x π) :
    ∀ᵐ ω ∂P, π.L 0 ω = max 0 (x-a) ∧ π.R 0 ω = max 0 (-x) := by
  filter_upwards [h.1.2.2,h.2] with ω hp hb
  let l := π.L 0 ω
  let r := π.R 0 ω
  have he : reserve M x π 0 ω = x-l+r := by
    simp [reserve,l,r,M.levy.start_zero]
  have hL := Noba2021.Bridges.initialRegulatorAtom (fun t => π.L t ω) hp.1 hp.2.2.1 hp.2.2.2.2.1
  have hR := Noba2021.Bridges.initialRegulatorAtom (fun t => π.R t ω) hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2
  have hLzero : reserve M x π 0 ω ≠ a → l = 0 := by
    intro hn
    have hh : pathMeasure (fun t => π.L t ω) {0} = 0 := by
      refine measure_mono_null (t := {t : ℝ | 0 ≤ t ∧ reserve M x π t.toNNReal ω = a}ᶜ) ?_ hb.2.1
      intro t ht hs
      have ht' : t = 0 := mem_singleton_iff.mp ht
      subst t
      exact hn (by simpa using hs.2)
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hL ▸ hh)) hp.2.2.1
  have hRzero : reserve M x π 0 ω ≠ 0 → r = 0 := by
    intro hn
    have hh : pathMeasure (fun t => π.R t ω) {0} = 0 := by
      refine measure_mono_null (t := {t : ℝ | 0 ≤ t ∧ reserve M x π t.toNNReal ω = 0}ᶜ) ?_ hb.2.2.1
      intro t ht hs
      have ht' : t = 0 := mem_singleton_iff.mp ht
      subst t
      exact hn (by simpa using hs.2)
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hR ▸ hh)) hp.2.2.2.1
  have hsing : l = 0 ∨ r = 0 := by
    obtain ⟨s,_,hl,hr⟩ := hb.2.2.2
    by_cases hs : (0:ℝ) ∈ s
    · have hzero := measure_mono_null (singleton_subset_iff.mpr hs) hl
      exact Or.inl (le_antisymm (ENNReal.ofReal_eq_zero.mp (hL ▸ hzero)) hp.2.2.1)
    · have hzero := measure_mono_null (singleton_subset_iff.mpr (show (0:ℝ) ∈ sᶜ from hs)) hr
      exact Or.inr (le_antisymm (ENNReal.ofReal_eq_zero.mp (hR ▸ hzero)) hp.2.2.2.1)
  have hlo : 0 ≤ x-l+r := he ▸ (hb.1 0).1
  have hhi : x-l+r ≤ a := he ▸ (hb.1 0).2
  have hl : 0 ≤ l := hp.2.2.1
  have hr : 0 ≤ r := hp.2.2.2.1
  change l = max 0 (x-a) ∧ r = max 0 (-x)
  by_cases hlt : l = 0
  · have hh : x ≤ a := by linarith
    have h₀ : r = max 0 (-x) := by
      by_cases hrt : r = 0
      · rw [hrt,max_eq_left]; linarith
      · have hb' : reserve M x π 0 ω = 0 := not_ne_iff.mp (mt hRzero hrt)
        rw [he,hlt] at hb'
        rw [max_eq_right (by linarith)]
        linarith
    exact ⟨hlt.trans (max_eq_left (sub_nonpos.mpr hh)).symm,h₀⟩
  · have hrt : r = 0 := hsing.resolve_left hlt
    have hE : reserve M x π 0 ω = a := not_ne_iff.mp (mt hLzero hlt)
    rw [he,hrt] at hE
    have hx : 0 ≤ x := by linarith
    rw [hrt,max_eq_left (neg_nonpos.mpr hx),max_eq_right (by linarith)]
    exact ⟨by linarith,rfl⟩
