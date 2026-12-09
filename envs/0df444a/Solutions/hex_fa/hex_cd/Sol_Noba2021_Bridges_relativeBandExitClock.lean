-- Prove2me | solution 1 for Noba2021.Bridges.relativeBandExitClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:21:57.12913+00:00
-- url     : https://prove2.me/submissions/d2503b55-8550-4334-ad4c-d1ff33603f4e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Theorems.hex_27.hex_8b.Thm_Noba2021_Bridges_strictPassageContact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (δ : ℝ) (hδ : 0 < δ) :
    let τ (ω : Ω) := min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω)
    IsStoppingTime F τ ∧
    (∀ᵐ ω ∂P,
      (∀ s : ℝ≥0, (s:WithTop ℝ≥0)<τ ω → |M.X s ω|≤δ) ∧
      (∀ s : ℝ≥0, τ ω=(s:WithTop ℝ≥0) → δ≤|M.X s ω|)) := by
  dsimp only
  let Y (t : ℝ≥0) (ω : Ω) := -M.X t ω
  let α := firstAbove M.X δ
  let β := firstAbove Y δ
  let τ (ω : Ω) := min (α ω) (β ω)
  have hc : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => M.X s ω) (Ici t) t :=
    M.levy.cadlag_ae.mono (fun _ h t => (h t).1)
  have hY : Adapted F Y := fun t => (M.adapted t).neg
  have hcY : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t :=
    hc.mono (fun _ H t => (H t).neg)
  have hα := Noba2021.Bridges.adaptedStrictPassageStopping M M.X δ M.adapted hc
  have hβ := Noba2021.Bridges.adaptedStrictPassageStopping M Y δ hY hcY
  refine ⟨hα.min hβ,?_⟩
  filter_upwards [hc,hcY] with ω ho hoY
  have Hα := Noba2021.Bridges.strictPassageContact M.X ω δ ho
  have Hβ := Noba2021.Bridges.strictPassageContact Y ω δ hoY
  constructor
  · intro s hs
    by_cases h : s=0
    · simp [h,M.levy.start_zero,hδ.le]
    · have hp : 0 < s := pos_iff_ne_zero.mpr h
      have hA := Hα.1 s hp (hs.trans_le (min_le_left _ _))
      have hB := Hβ.1 s hp (hs.trans_le (min_le_right _ _))
      exact abs_le.mpr ⟨by linarith [show Y s ω=-M.X s ω from rfl],hA⟩
  · intro s hs
    change min (α ω) (β ω) = (s:WithTop ℝ≥0) at hs
    by_cases h : α ω≤β ω
    · have H := Hα.2 s (by simpa only [min_eq_left h] using hs)
      exact H.trans (le_abs_self _)
    · have H := Hβ.2 s (by simpa only [min_eq_right (not_le.mp h).le] using hs)
      exact H.trans (neg_le_abs _)
