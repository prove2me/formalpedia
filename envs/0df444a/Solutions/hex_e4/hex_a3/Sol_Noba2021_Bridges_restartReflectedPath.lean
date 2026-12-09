-- Prove2me | solution 1 for Noba2021.Bridges.restartReflectedPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:21:54.766232+00:00
-- url     : https://prove2.me/submissions/a4846582-8bfa-4627-a441-2538c0692eb6

import Theorems.hex_05.hex_32.Thm_Noba2021_Bridges_stieltjesRestart
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (s b : ℝ) (L R : StieltjesFunction ℝ)
    (hB : ∀ t, Y t-L t+R t ∈ Icc 0 b)
    (hL : L.measure {t | Y t-L t+R t < b} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0) :
    let Z := fun t => Y (max s t) + (-L s + R s)
    ∃ U V : StieltjesFunction ℝ,
      (∀ t ≤ s, U t = 0 ∧ V t = 0) ∧
      (∀ t ≥ s, U t = L t-L s ∧ V t = R t-R s) ∧
      (∀ t, Z t-U t+V t ∈ Icc 0 b) ∧
      U.measure {t | Z t-U t+V t < b} = 0 ∧
      V.measure {t | 0 < Z t-U t+V t} = 0 := by
  dsimp only
  let Z (t : ℝ) := Y (max s t) + (-L s + R s)
  obtain ⟨U,hU,hUμ⟩ := Noba2021.Bridges.stieltjesRestart L s
  obtain ⟨V,hV,hVμ⟩ := Noba2021.Bridges.stieltjesRestart R s
  have hn (t : ℝ) (ht : t ≤ s) : U t = 0 ∧ V t = 0 := by
    rw [hU,hV,max_eq_left (sub_nonpos.mpr (L.mono ht)),
      max_eq_left (sub_nonpos.mpr (R.mono ht))]
    exact ⟨rfl,rfl⟩
  have hp (t : ℝ) (ht : s ≤ t) : U t = L t-L s ∧ V t = R t-R s := by
    rw [hU,hV,max_eq_right (sub_nonneg.mpr (L.mono ht)),
      max_eq_right (sub_nonneg.mpr (R.mono ht))]
    exact ⟨rfl,rfl⟩
  have he (t : ℝ) (ht : s ≤ t) : Z t-U t+V t = Y t-L t+R t := by
    rw [(hp t ht).1,(hp t ht).2]
    dsimp [Z]
    rw [max_eq_right ht]
    ring
  refine ⟨U,V,hn,hp,?_,?_,?_⟩
  · intro t
    change Z t-U t+V t ∈ _
    rcases le_or_gt t s with h | h
    · rw [(hn t h).1,(hn t h).2]
      simp only [sub_zero,add_zero,Z,max_eq_left h]
      convert hB s using 1 <;> ring
    · rw [he t h.le]
      exact hB t
  · change U.measure {t | Z t-U t+V t < b} = 0
    rw [hUμ,Measure.restrict_apply' measurableSet_Ioi]
    exact measure_mono_null (fun t ht => by
      have hh := ht.1
      change Z t-U t+V t < b at hh
      rwa [he t ht.2.le] at hh) hL
  · change V.measure {t | 0 < Z t-U t+V t} = 0
    rw [hVμ,Measure.restrict_apply' measurableSet_Ioi]
    exact measure_mono_null (fun t ht => by
      have hh := ht.1
      change 0 < Z t-U t+V t at hh
      rwa [he t ht.2.le] at hh) hR
