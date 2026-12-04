-- Prove2me | solution 1 for MindUploadRounding.double_half_up_effective_shift
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-04T13:29:24.767157+00:00
-- url     : https://prove2.me/submissions/753003af-c1f0-43e3-9740-7b6a2b180e7e

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

theorem solution (x : ℝ) (k T : ℤ) (hk : 0 < k) :
    let f : ℝ := 2 * (k : ℝ)
    let y : ℤ := ⌊f * x + 1/2⌋
    (⌊(y : ℝ) / f + 1/2⌋ = ⌊x + 1/2 + (1/2)/f⌋) ∧
    ((⌊x + 1/2⌋ < T ∧ T ≤ ⌊(y : ℝ) / f + 1/2⌋) ↔
      (T : ℝ) - 1/2 - (1/2)/f ≤ x ∧ x < (T : ℝ) - 1/2) := by
  dsimp only
  set f : ℝ := 2 * (k : ℝ) with hf
  set y : ℤ := ⌊f * x + 1/2⌋ with hy
  set s : ℝ := x + 1/2 + (1/2)/f with hs
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hfpos : (0:ℝ) < f := by rw [hf]; positivity
  have hA0 : 0 ≤ f * x + 1/2 - (y : ℝ) := by
    have h := Int.floor_le (f * x + 1/2)
    rw [← hy] at h
    linarith
  have hA1 : f * x + 1/2 - (y : ℝ) < 1 := by
    have h := Int.lt_floor_add_one (f * x + 1/2)
    rw [← hy] at h
    linarith
  have hsA : s - (f * x + 1/2 - (y : ℝ)) / f = (y : ℝ) / f + 1/2 := by
    rw [hs]
    field_simp
    ring
  set n : ℤ := ⌊s⌋ with hn
  have hns : (n : ℝ) ≤ s := by
    have h := Int.floor_le s
    rwa [← hn] at h
  have hsn : s < (n : ℝ) + 1 := by
    have h := Int.lt_floor_add_one s
    rwa [← hn] at h
  have hcast : ((y + k - n * (2*k) : ℤ) : ℝ)
      = f * (s - (n:ℝ)) - (f * x + 1/2 - (y : ℝ)) := by
    rw [hs, hf]
    push_cast
    field_simp
    ring
  have hInt : (0:ℤ) ≤ y + k - n * (2*k) := by
    have hge : (0:ℝ) ≤ f * (s - (n:ℝ)) := mul_nonneg (le_of_lt hfpos) (by linarith)
    have hlow : (-1:ℝ) < ((y + k - n * (2*k) : ℤ) : ℝ) := by
      rw [hcast]
      linarith
    have hzi : (-1:ℤ) < y + k - n * (2*k) := by exact_mod_cast hlow
    omega
  have hAle : f * x + 1/2 - (y : ℝ) ≤ f * (s - (n:ℝ)) := by
    have h0 : (0:ℝ) ≤ ((y + k - n * (2*k) : ℤ) : ℝ) := by exact_mod_cast hInt
    linarith
  have hAdiv : (f * x + 1/2 - (y : ℝ)) / f ≤ s - (n:ℝ) := by
    rw [div_le_iff₀ hfpos]
    linarith
  have hfloor : ⌊(y : ℝ) / f + 1/2⌋ = ⌊s⌋ := by
    have hmain : ⌊(y : ℝ) / f + 1/2⌋ = n := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [← hsA]
        linarith
      · rw [← hsA]
        have h0 : 0 ≤ (f * x + 1/2 - (y : ℝ)) / f := div_nonneg hA0 (le_of_lt hfpos)
        linarith
    rw [hmain, hn]
  constructor
  · exact hfloor
  · constructor
    · rintro ⟨hlt, hle⟩
      rw [hfloor] at hle
      rw [Int.le_floor] at hle
      rw [Int.floor_lt] at hlt
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor
      · rw [Int.floor_lt]
        linarith
      · rw [hfloor, Int.le_floor]
        linarith
