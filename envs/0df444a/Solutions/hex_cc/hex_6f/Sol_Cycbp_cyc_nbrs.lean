-- Prove2me | solution 1 for Cycbp.cyc_nbrs
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:09:27.625463+00:00
-- url     : https://prove2.me/submissions/5fda76c9-3845-4fce-822c-578f54ee8370

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Divisibility.Basic

open SimpleGraph
open Cycbp

theorem solution {k : ℕ} (hk2 : 2 ≤ k) (s : ℤ) (w : Fin k)
    (h : (Jg k 1).Adj (cv (by omega) s) w) :
    w = cv (by omega) (s - 1) ∨ w = cv (by omega) (s + 1) := by
  have hkpos : 0 < k := by omega
  have hk2z : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
  -- Work with a fixed proof of `0 < k`; proof irrelevance makes this the same vertex.
  have h' : (Jg k 1).Adj (cv hkpos s) w := h
  show w = cv hkpos (s - 1) ∨ w = cv hkpos (s + 1)
  obtain ⟨_hne, hdisj⟩ := h'
  have haval : ((cv hkpos s).val : ℤ) = s % (k : ℤ) := cv_val hkpos s
  have hw0 : (0 : ℤ) ≤ (w.val : ℤ) := Int.natCast_nonneg _
  have hwk : (w.val : ℤ) < (k : ℤ) := by exact_mod_cast w.isLt
  -- If `(w-a)%k = 1` with `a = s%k`, then `w = (s+1)%k` as integers.
  have keyplus : ((w.val : ℤ) - (cv hkpos s).val) % (k : ℤ) = 1 →
      (w.val : ℤ) = (s + 1) % (k : ℤ) := by
    intro h1
    rw [haval] at h1
    have h1k : (1 : ℤ) % (k : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hmod : Int.ModEq (k : ℤ) ((w.val : ℤ) - s % (k : ℤ)) 1 := by
      show ((w.val : ℤ) - s % (k : ℤ)) % (k : ℤ) = (1 : ℤ) % (k : ℤ)
      rw [h1, h1k]
    have hdvd : (k : ℤ) ∣ 1 - ((w.val : ℤ) - s % (k : ℤ)) := Int.modEq_iff_dvd.mp hmod
    have hdvd2 : (k : ℤ) ∣ s - s % (k : ℤ) := by
      refine ⟨s / (k : ℤ), ?_⟩
      have hde := Int.mul_ediv_add_emod s (k : ℤ)
      omega
    have hdvd3 : (k : ℤ) ∣ (s + 1) - (w.val : ℤ) := by
      have heq : (s + 1) - (w.val : ℤ)
          = (s - s % (k : ℤ)) + (1 - ((w.val : ℤ) - s % (k : ℤ))) := by ring
      rw [heq]
      exact dvd_add hdvd2 hdvd
    have hmod2 : Int.ModEq (k : ℤ) (w.val : ℤ) (s + 1) := Int.modEq_iff_dvd.mpr hdvd3
    have h2 : (w.val : ℤ) % (k : ℤ) = (s + 1) % (k : ℤ) := hmod2
    have hwk' : (w.val : ℤ) % (k : ℤ) = (w.val : ℤ) := Int.emod_eq_of_lt hw0 hwk
    rw [hwk'] at h2
    exact h2
  -- If `(a-w)%k = 1` with `a = s%k`, then `w = (s-1)%k` as integers.
  have keyminus : (((cv hkpos s).val : ℤ) - (w.val : ℤ)) % (k : ℤ) = 1 →
      (w.val : ℤ) = (s - 1) % (k : ℤ) := by
    intro h1
    rw [haval] at h1
    have h1k : (1 : ℤ) % (k : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hmod : Int.ModEq (k : ℤ) (s % (k : ℤ) - (w.val : ℤ)) 1 := by
      show (s % (k : ℤ) - (w.val : ℤ)) % (k : ℤ) = (1 : ℤ) % (k : ℤ)
      rw [h1, h1k]
    have hdvd : (k : ℤ) ∣ 1 - (s % (k : ℤ) - (w.val : ℤ)) := Int.modEq_iff_dvd.mp hmod
    have hdvd2 : (k : ℤ) ∣ s - s % (k : ℤ) := by
      refine ⟨s / (k : ℤ), ?_⟩
      have hde := Int.mul_ediv_add_emod s (k : ℤ)
      omega
    have hdvd3 : (k : ℤ) ∣ (s - 1) - (w.val : ℤ) := by
      have heq : (s - 1) - (w.val : ℤ)
          = (s - s % (k : ℤ)) - (1 - (s % (k : ℤ) - (w.val : ℤ))) := by ring
      rw [heq]
      exact dvd_sub hdvd2 hdvd
    have hmod2 : Int.ModEq (k : ℤ) (w.val : ℤ) (s - 1) := Int.modEq_iff_dvd.mpr hdvd3
    have h2 : (w.val : ℤ) % (k : ℤ) = (s - 1) % (k : ℤ) := hmod2
    have hwk' : (w.val : ℤ) % (k : ℤ) = (w.val : ℤ) := Int.emod_eq_of_lt hw0 hwk
    rw [hwk'] at h2
    exact h2
  have finplus : (w.val : ℤ) = (s + 1) % (k : ℤ) → w = cv hkpos (s + 1) := by
    intro hv
    apply Fin.ext
    have hz : (w.val : ℤ) = ((cv hkpos (s + 1)).val : ℤ) := by
      rw [cv_val hkpos (s + 1)]
      exact hv
    exact_mod_cast hz
  have finminus : (w.val : ℤ) = (s - 1) % (k : ℤ) → w = cv hkpos (s - 1) := by
    intro hv
    apply Fin.ext
    have hz : (w.val : ℤ) = ((cv hkpos (s - 1)).val : ℤ) := by
      rw [cv_val hkpos (s - 1)]
      exact hv
    exact_mod_cast hz
  rcases hdisj with h1 | h1 | ⟨hcv, hw⟩ | ⟨hcv, hw⟩
  · exact Or.inr (finplus (keyplus h1))
  · exact Or.inl (finminus (keyminus h1))
  · -- Chord case: `c_s = 0`, `w = 1`, so `(w - c_s) % k = 1 % k = 1`.
    apply Or.inr
    apply finplus
    apply keyplus
    have hcvz : ((cv hkpos s).val : ℤ) = 0 := by exact_mod_cast hcv
    have hwz : (w.val : ℤ) = 1 := by exact_mod_cast hw
    rw [hcvz, hwz]
    simp only [sub_zero]
    exact Int.emod_eq_of_lt (by norm_num) (by omega)
  · -- Chord case: `c_s = 1`, `w = 0`, so `(c_s - w) % k = 1 % k = 1`.
    apply Or.inl
    apply finminus
    apply keyminus
    have hcvz : ((cv hkpos s).val : ℤ) = 1 := by exact_mod_cast hcv
    have hwz : (w.val : ℤ) = 0 := by exact_mod_cast hw
    rw [hcvz, hwz]
    simp only [sub_zero]
    exact Int.emod_eq_of_lt (by norm_num) (by omega)
