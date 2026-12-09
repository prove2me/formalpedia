-- Prove2me | solution 1 for Cycbp.closed_path_adj_mod_aux
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:36:44.59052+00:00
-- url     : https://prove2.me/submissions/0ed68876-662d-4254-b5a3-d1a059299912

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath

namespace Cycbp

universe u

/-- A sub-path `f a, …, f (a + l)` of a path-function. -/
theorem IsPathFn.sub_closedMod {V : Type u} {G : SimpleGraph V} {n : ℕ} {f : ℕ → V} {x y : V}
    (hf : IsPathFn G n f x y) (a l : ℕ) (h : a + l + 1 ≤ n) :
    IsPathFn G (l + 1) (fun i => f (a + i)) (f a) (f (a + l)) where
  pos := by omega
  start := by simp
  stop := by simp
  adj i hi := by
    have := hf.adj (a + i) (by omega)
    rwa [show a + i + 1 = a + (i + 1) by omega] at this
  inj i j hi hj e := by
    have := hf.inj (a + i) (a + j) (by omega) (by omega) e
    omega

end Cycbp

open Cycbp
universe u

theorem solution {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) :
    ∀ m : ℕ, ∀ (f : ℕ → V) (x y : V), IsPathFn G (m + 1) f x y → m % (k - 2) = 1 →
      G.Adj x y := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro f x y hf hm
  by_cases hmk : m < k - 1
  · have hm1 : m = 1 := by
      rcases (show m < k - 2 ∨ m = k - 2 by omega) with h | h
      · rw [Nat.mod_eq_of_lt h] at hm; exact hm
      · rw [h, Nat.mod_self] at hm; omega
    subst hm1
    rw [← hf.start, ← hf.stop]
    exact hf.adj 0 (by omega)
  · replace hmk : k - 1 ≤ m := by omega
    have hadj : G.Adj (f 0) (f (k - 1)) := by
      apply hcl
      · intro e
        have := hf.inj 0 (k - 1) (by omega) (by omega) e
        omega
      · have := (hf.sub_closedMod 0 (k - 1) (by omega)).hasKPath
        rwa [show k - 1 + 1 = k by omega, Nat.zero_add] at this
    have hg : IsPathFn G (m - (k - 2) + 1)
        (fun i => if i = 0 then f 0 else f (i + (k - 2))) x y := by
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · simp [hf.start]
      · show (if m - (k - 2) + 1 - 1 = 0 then f 0 else f (m - (k - 2) + 1 - 1 + (k - 2))) = y
        rw [if_neg (by omega), show m - (k - 2) + 1 - 1 + (k - 2) = m + 1 - 1 by omega]
        exact hf.stop
      · intro i hi
        by_cases h0 : i = 0
        · subst h0
          simp only [if_true, if_neg (show (0 + 1 : ℕ) ≠ 0 by omega)]
          rwa [show 0 + 1 + (k - 2) = k - 1 by omega]
        · simp only [if_neg h0, if_neg (show i + 1 ≠ 0 by omega)]
          have := hf.adj (i + (k - 2)) (by omega)
          rwa [show i + (k - 2) + 1 = i + 1 + (k - 2) by omega] at this
      · intro i j hi hj e
        by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
        · omega
        · simp only [if_pos hi0, if_neg hj0] at e
          have := hf.inj 0 (j + (k - 2)) (by omega) (by omega) e
          omega
        · simp only [if_neg hi0, if_pos hj0] at e
          have := hf.inj (i + (k - 2)) 0 (by omega) (by omega) e
          omega
        · simp only [if_neg hi0, if_neg hj0] at e
          have := hf.inj (i + (k - 2)) (j + (k - 2)) (by omega) (by omega) e
          omega
    refine ih (m - (k - 2)) (by omega) _ x y hg ?_
    rw [← Nat.mod_eq_sub_mod (by omega)]
    exact hm
