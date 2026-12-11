-- Prove2me | solution 1 for Mata2024.Bridges.clippedPayoffCostMonotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:13:36.094388+00:00
-- url     : https://prove2.me/submissions/d13aba4c-d0a4-47f3-b70e-95f2759d6b4c

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (α r β : ℝ) (hr : 0 < r) (w : ℝ→ℝ) (hw : Payoff w α r β)
    (hLeft : ∀ x > 0,
      Tendsto (fun y => rightSlope w (max 0 y)) (𝓝[<] x) (𝓝 (leftSlope w x)) ∧
        leftSlope w x ∈ Icc 0 (β*α/r)) :
    let l (p y : ℝ) := β*α-r*mixedSlope w p y
    Monotone (l 0) ∧ Monotone (l 1) := by
  let R (y : ℝ) := rightSlope w (max 0 y)
  let L (y : ℝ) := if y ≤ 0 then rightSlope w 0 else leftSlope w y
  let l (p y : ℝ) := β*α-r*mixedSlope w p y
  obtain ⟨_,hRange,hChord,_⟩ := Mata2024.Bridges.concaveRightSlopes w (β*α/r)
    hw.2.2.1 hw.2.2.2.1
  have hA : Antitone R := by
    intro a b hab
    rcases (max_le_max_left 0 hab).eq_or_lt with he|hl
    · simp [R,he]
    · exact (hChord _ (le_max_left 0 a) _ hl).1.trans (hChord _ (le_max_left 0 a) _ hl).2
  have hAR (y : ℝ) : l 0 y = β*α-r*R y := by
    by_cases h : y ≤ 0
    · simp [l,mixedSlope,R,max_eq_left h,h]
    · simp [l,mixedSlope,R,max_eq_right (le_of_not_ge h),h]
  have hAL (y : ℝ) : l 1 y = β*α-r*L y := by
    by_cases h : y ≤ 0 <;> simp [l,mixedSlope,L,h]
  have hLA : Antitone L := by
    intro a b hab
    by_cases hb : b ≤ 0
    · simp [L,hb,hab.trans hb]
    have hb' : 0<b := lt_of_not_ge hb
    rcases hab.eq_or_lt with he|hl
    · rw [he]
    have hL (x : ℝ) (hx : 0<x) : leftSlope w x = sInf (R '' Iio x) := by
      exact tendsto_nhds_unique (hLeft x hx).1 (hA.tendsto_nhdsLT x)
    have hBr (x : ℝ) : BddBelow (R '' Iio x) := ⟨0, by
      rintro z ⟨y,hy,rfl⟩; exact (hRange _ (le_max_left 0 y)).1⟩
    rw [show L b = leftSlope w b by simp [L,hb],hL b hb']
    by_cases ha : a ≤ 0
    · rw [show L a = R 0 by simp [L,R,ha]]
      exact csInf_le (hBr b) ⟨0,hb',rfl⟩
    · rw [show L a = leftSlope w a by simp [L,ha],hL a (lt_of_not_ge ha)]
      exact csInf_le_csInf (hBr b) ((show (Iio a).Nonempty from ⟨a-1,by change a-1<a; linarith⟩).image R)
        (image_mono (Iio_subset_Iio hab))
  dsimp only
  constructor
  · intro a b hab
    change l 0 a ≤ l 0 b
    rw [hAR,hAR]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hA hab) hr.le) _
  · intro a b hab
    change l 1 a ≤ l 1 b
    rw [hAL,hAL]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hLA hab) hr.le) _
