-- Prove2me | solution 1 for Cycbp.path_S0_II
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:01:21.457648+00:00
-- url     : https://prove2.me/submissions/1df537e8-f806-415b-b44c-64340576d6de

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_7a.hex_5e.Thm_Cycbp_PP1_adj

namespace Cycbp

open SimpleGraph

/-- A `k`-path given by vertex positions `g 0, …, g (k−1)` (all `< n`). -/
theorem hasKPath_of_vals {n k : ℕ} {G : SimpleGraph (Fin n)} (g : ℕ → ℕ) (hk : 0 < k)
    (hlt : ∀ t, t < k → g t < n)
    (hadj : ∀ t (h : t + 1 < k), G.Adj ⟨g t, hlt t (by omega)⟩ ⟨g (t + 1), hlt _ h⟩)
    (hinj : ∀ t₁ t₂, t₁ < k → t₂ < k → g t₁ = g t₂ → t₁ = t₂)
    (x y : Fin n) (hx : g 0 = x.val) (hy : g (k - 1) = y.val) : HasKPath G k x y := by
  let f : ℕ → Fin n := fun t => if h : t < k then ⟨g t, hlt t h⟩ else x
  refine IsPathFn.hasKPath (f := f) ⟨hk, ?_, ?_, ?_, ?_⟩
  · simp only [f, hk, dite_true]; ext; exact hx
  · simp only [f, show k - 1 < k by omega, dite_true]; ext; exact hy
  · intro t ht
    simp only [f, show t < k by omega, ht, dite_true]
    exact hadj t ht
  · intro t₁ t₂ h₁ h₂ e
    simp only [f, h₁, h₂, dite_true] at e
    exact hinj t₁ t₂ h₁ h₂ (congrArg Fin.val e)

/-- A `k`-path of `P_n^1` given by positions whose consecutive differences are `±1` or `±b`. -/
theorem PP1_kpath {k n : ℕ} (hk : 3 ≤ k) (g : ℕ → ℕ) (hlt : ∀ t, t < k → g t < n)
    (hstep : ∀ t, t + 1 < k → (g t + 1 = g (t + 1) ∨ g (t + 1) + 1 = g t ∨
      g t + (k - 1) = g (t + 1) ∨ g (t + 1) + (k - 1) = g t))
    (hinj : ∀ t₁ t₂, t₁ < k → t₂ < k → g t₁ = g t₂ → t₁ = t₂)
    (x y : Fin n) (hx : g 0 = x.val) (hy : g (k - 1) = y.val) : HasKPath (PP k n 1) k x y :=
  hasKPath_of_vals g (by omega) hlt (fun t h => (PP1_adj hk).mpr (hstep t h)) hinj x y hx hy

end Cycbp

open Cycbp
open SimpleGraph

/-- **Round 2, case (S_0)(II).** `s = 0`, `q ≥ 1`; `x < q − 1` and `b + p ≤ n`:
`x‥0, then +b, up to b+p−1, then −b, down to x+e`. -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) {x y : Fin n} {p q : ℕ} (hq : 1 ≤ q)
    (hpq : p + q = k - 1) (he : y.val + q = x.val + p) (hpq2 : q + 1 < p)
    (hl : x.val + 1 < q) (hr : (k - 1) + p ≤ n) : HasKPath (PP k n 1) k x y := by
  let g : ℕ → ℕ := fun t =>
    if t ≤ x.val then x.val - t else if t ≤ x.val + p then (k - 1) + t - x.val - 1
    else 2 * p + x.val - t
  have g1 : ∀ t, t ≤ x.val → g t = x.val - t := fun t h => by simp [g, h]
  have g2 : ∀ t, x.val < t → t ≤ x.val + p → g t = (k - 1) + t - x.val - 1 := fun t h h' => by
    simp only [g]; split_ifs <;> omega
  have g3 : ∀ t, x.val + p < t → g t = 2 * p + x.val - t := fun t h => by
    simp only [g]; split_ifs <;> omega
  refine PP1_kpath (by omega) g ?_ ?_ ?_ x y (g1 0 (by omega)) ?_
  · intro t ht
    rcases (by omega : t ≤ x.val ∨ (x.val < t ∧ t ≤ x.val + p) ∨ x.val + p < t) with h | h | h
    · rw [g1 t h]; omega
    · rw [g2 t h.1 h.2]; omega
    · rw [g3 t h]; omega
  · intro t ht
    rcases (by omega : t + 1 ≤ x.val ∨ t = x.val ∨ (x.val < t ∧ t + 1 ≤ x.val + p) ∨
        t = x.val + p ∨ x.val + p < t) with h | h | h | h | h
    · rw [g1 t (by omega), g1 (t + 1) h]; omega
    · rw [g1 t (by omega), g2 (t + 1) (by omega) (by omega)]; omega
    · rw [g2 t h.1 (by omega), g2 (t + 1) (by omega) h.2]; omega
    · rw [g2 t (by omega) (by omega), g3 (t + 1) (by omega)]; omega
    · rw [g3 t h, g3 (t + 1) (by omega)]; omega
  · intro t₁ t₂ h₁ h₂ e
    rcases (by omega : t₁ ≤ x.val ∨ (x.val < t₁ ∧ t₁ ≤ x.val + p) ∨ x.val + p < t₁) with a | a | a <;>
    rcases (by omega : t₂ ≤ x.val ∨ (x.val < t₂ ∧ t₂ ≤ x.val + p) ∨ x.val + p < t₂) with c | c | c
    · rw [g1 t₁ a, g1 t₂ c] at e; omega
    · rw [g1 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g1 t₁ a, g3 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g1 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g2 t₂ c.1 c.2] at e; omega
    · rw [g2 t₁ a.1 a.2, g3 t₂ c] at e; omega
    · rw [g3 t₁ a, g1 t₂ c] at e; omega
    · rw [g3 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g3 t₁ a, g3 t₂ c] at e; omega
  · rw [g3 (k - 1) (by omega)]; omega
