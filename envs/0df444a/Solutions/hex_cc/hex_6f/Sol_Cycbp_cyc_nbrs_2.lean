-- Prove2me | solution 2 for Cycbp.cyc_nbrs
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:25:13.328023+00:00
-- url     : https://prove2.me/submissions/1c6d6b49-7390-47f8-8faa-7f2d6767b3de

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

theorem cv_of_lt (hk : 0 < k) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < k) : ((cv hk x).val : ℤ) = x := by
  rw [cv_val, Int.emod_eq_of_lt h0 h1]

end Coord

namespace Blk

end Blk

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem cv_self (hk : 0 < k) (u : Fin k) : cv hk (u.val : ℤ) = u := by
  apply Fin.ext
  have := cv_of_lt hk (x := (u.val : ℤ)) (by omega) (by omega)
  exact_mod_cast this

theorem cv_eq_of_dvd (hk : 0 < k) {a b : ℤ} (h : (k : ℤ) ∣ a - b) : cv hk a = cv hk b :=
  (cv_eq_iff hk).mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h))

theorem dvd_of_emod_one (hk2 : 2 ≤ k) {a : ℤ} (h : a % k = 1) : (k : ℤ) ∣ a - 1 := by
  apply Int.dvd_of_emod_eq_zero
  rw [Int.sub_emod, h, show (1 : ℤ) % k = 1 from Int.emod_eq_of_lt (by omega) (by omega), sub_self,
    Int.zero_emod]

theorem dvd_of_emod_eq (_hk : 0 < k) {a : ℤ} {c : ℕ} (hc : c < k) (h : a % k = c) :
    (k : ℤ) ∣ a - c := by
  apply Int.dvd_of_emod_eq_zero
  rw [Int.sub_emod, h, show (c : ℤ) % k = c from Int.emod_eq_of_lt (by omega) (by omega), sub_self,
    Int.zero_emod]

/-- Adjacency in `J(k,j)` by representatives. -/
theorem Jg_adj_cv (hk2 : 2 ≤ k) {j : ℕ} {x y : ℤ}
    (h : (Jg k j).Adj (cv (by omega) x) (cv (by omega) y)) :
    (y - x) % k = 1 ∨ (x - y) % k = 1 ∨ (x % k = 0 ∧ y % k = j) ∨ (x % k = j ∧ y % k = 0) := by
  have hk : 0 < k := by omega
  obtain ⟨-, h⟩ := h
  have ex := cv_val hk x
  have ey := cv_val hk y
  rw [ex, ey, ← Int.sub_emod, ← Int.sub_emod] at h
  rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)) <;> omega
  · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)) <;> omega

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {k : ℕ}

/-- In the cycle `J(k,1) = C_k`, the neighbours of `c_s` are `c_{s-1}` and `c_{s+1}`. -/
theorem solution (hk2 : 2 ≤ k) (s : ℤ) (w : Fin k) (h : (Jg k 1).Adj (cv (by omega) s) w) :
    w = cv (by omega) (s - 1) ∨ w = cv (by omega) (s + 1) := by
  have hk : 0 < k := by omega
  rw [← cv_self hk w] at h ⊢
  rcases Jg_adj_cv hk2 h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; apply cv_eq_of_dvd hk
    have := dvd_of_emod_one hk2 h
    rwa [show (w.val : ℤ) - (s + 1) = (w.val : ℤ) - s - 1 by ring]
  · left; apply cv_eq_of_dvd hk
    obtain ⟨m, hm⟩ := dvd_of_emod_one hk2 h
    exact ⟨-m, by linarith⟩
  · right; apply cv_eq_of_dvd hk
    have d1 := Int.dvd_of_emod_eq_zero h1
    have d2 := dvd_of_emod_eq hk (c := 1) (by omega) h2
    obtain ⟨m1, hm1⟩ := d1
    obtain ⟨m2, hm2⟩ := d2
    exact ⟨m2 - m1, by push_cast at hm2; linarith⟩
  · left; apply cv_eq_of_dvd hk
    have d1 := dvd_of_emod_eq hk (c := 1) (by omega) h1
    have d2 := Int.dvd_of_emod_eq_zero h2
    obtain ⟨m1, hm1⟩ := d1
    obtain ⟨m2, hm2⟩ := d2
    exact ⟨m2 - m1, by push_cast at hm1; linarith⟩
