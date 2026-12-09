-- Prove2me | solution 2 for Cycbp.cycle_path_ends
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:25:46.46271+00:00
-- url     : https://prove2.me/submissions/f7085908-1a08-415d-b2e1-ebf16e872809

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Theorems.hex_d9.hex_7b.Thm_Cycbp_IsPathFn_interior
import Theorems.hex_cc.hex_6f.Thm_Cycbp_cyc_nbrs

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

section J

variable {k : ℕ}

theorem cv_ne_succ (hk2 : 2 ≤ k) (x : ℤ) : cv (k := k) (by omega) x ≠ cv (k := k) (by omega) (x + 1) := by
  intro h
  have h' := (cv_eq_iff (by omega)).mp h
  have := Int.emod_emod_of_dvd x (dvd_refl (k : ℤ))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show x - (x + 1) = -1 by ring] at h'
  have h2 : (-1 : ℤ) % k = k - 1 := by
    rw [show (-1 : ℤ) = (k - 1) + k * (-1) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h2] at h'
  omega

theorem Jg_cyc (hk2 : 2 ≤ k) (j : ℕ) (x : ℤ) :
    (Jg k j).Adj (cv (by omega) x) (cv (by omega) (x + 1)) := by
  refine ⟨cv_ne_succ hk2 x, Or.inl ?_⟩
  rw [cv_val, cv_val, ← Int.sub_emod, show x + 1 - x = 1 by ring]
  exact Int.emod_eq_of_lt (by omega) (by omega)

end J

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

theorem cv_ne_two (hk3 : 3 ≤ k) (S : ℤ) : cv (k := k) (by omega) (S + 1) ≠ cv (by omega) (S - 1) := by
  intro h
  have := (cv_eq_iff (by omega)).mp h
  have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp this)
  rw [show S + 1 - (S - 1) = 2 by ring] at hd
  have := Int.le_of_dvd (by norm_num) hd
  omega

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {k : ℕ}

/-- **A Hamiltonian path of `C_k` has adjacent ends** (`k ≥ 3`): it runs around the cycle. -/
theorem solution (hk3 : 3 ≤ k) {f : ℕ → Fin k} {a b : Fin k}
    (hf : IsPathFn (Jg k 1) k f a b) : (Jg k 1).Adj a b := by
  have hk : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  set s0 : ℤ := ((f 0).val : ℤ) with hs0
  have f0 : f 0 = cv hk s0 := (cv_self hk (f 0)).symm
  have a1 := hf.adj 0 (by omega)
  rw [f0] at a1
  -- the direction `d = ±1`, and `f t = c_{s0 + d t}`
  have run : ∀ d : ℤ, (d = 1 ∨ d = -1) → f 1 = cv hk (s0 + d) →
      ∀ t, t + 1 < k → f t = cv hk (s0 + d * t) ∧ f (t + 1) = cv hk (s0 + d * (t + 1)) := by
    intro d hd h1 t
    induction t with
    | zero => intro _; simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, mul_one]; exact ⟨f0, h1⟩
    | succ t ih =>
      intro ht
      obtain ⟨e0, e1⟩ := ih (by omega)
      refine ⟨by rw [e1]; push_cast; ring_nf, ?_⟩
      have hN : ∀ w, (Jg k 1).Adj (f (t + 1)) w →
          w = cv hk (s0 + d * (t + 1) - 1) ∨ w = cv hk (s0 + d * (t + 1) + 1) := by
        intro w hw; rw [e1] at hw; exact cyc_nbrs hk2 _ w hw
      rcases hf.interior (i := t + 1) (by omega) (by omega) hN with ⟨g0, g2⟩ | ⟨g0, g2⟩ <;>
        rw [show t + 1 - 1 = t by omega] at g0 <;> rw [e0] at g0 <;> rcases hd with rfl | rfl
      · rw [g2]; push_cast; ring_nf
      · exfalso
        apply cv_ne_two hk3 (s0 + -1 * ((t : ℤ) + 1))
        rw [← g0]; congr 1; ring
      · exfalso
        apply cv_ne_two hk3 (s0 + 1 * ((t : ℤ) + 1))
        rw [← g0]; congr 1; ring
      · rw [g2]; push_cast; ring_nf
  have hb : f (k - 1) = b := hf.stop
  have ha : f 0 = a := hf.start
  rcases cyc_nbrs hk2 s0 (f 1) a1 with h1 | h1
  · -- d = -1: f (k-1) = c_{s0 - (k-1)} = c_{s0 + 1}
    have := (run (-1) (Or.inr rfl) (by rw [h1]; ring_nf) (k - 2) (by omega)).2
    rw [show k - 2 + 1 = k - 1 by omega, hb] at this
    rw [← ha, this, f0, cv_eq_of_dvd hk (a := s0 + -1 * (((k - 2 : ℕ) : ℤ) + 1)) (b := s0 + 1)
      ⟨-1, by push_cast [show 2 ≤ k by omega]; ring⟩]
    exact Jg_cyc hk2 1 s0
  · have := (run 1 (Or.inl rfl) (by rw [h1]) (k - 2) (by omega)).2
    rw [show k - 2 + 1 = k - 1 by omega, hb] at this
    rw [← ha, this, f0, cv_eq_of_dvd hk (a := s0 + 1 * (((k - 2 : ℕ) : ℤ) + 1)) (b := s0 - 1)
      ⟨1, by push_cast [show 2 ≤ k by omega]; ring⟩]
    have := Jg_cyc hk2 1 (s0 - 1)
    rw [sub_add_cancel] at this
    exact this.symm
