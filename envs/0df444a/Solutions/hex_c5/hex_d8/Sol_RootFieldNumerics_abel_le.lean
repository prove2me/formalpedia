-- Prove2me | solution 1 for RootFieldNumerics.abel_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:02:55.169273+00:00
-- url     : https://prove2.me/submissions/008cff2c-1510-432f-a9fd-644690b22782

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

set_option autoImplicit false
open scoped BigOperators

private lemma prefix_last_eq_sum {n : ℕ} (u : Fin (n + 1) → ℝ) :
    (∑ k ∈ Finset.Iic (Fin.last n), u k) = ∑ k, u k := by
  have hI : Finset.Iic (Fin.last n) = Finset.univ := by
    ext i
    simp [Fin.le_last]
  rw [hI]

private lemma weighted_sum_lower_bound (n : ℕ) (f u : Fin (n + 1) → ℝ)
    (hf : ∀ a b, a ≤ b → f b ≤ f a)
    (hu : ∀ i, 0 ≤ ∑ k ∈ Finset.Iic i, u k) :
    f (Fin.last n) * (∑ k, u k) ≤ ∑ k, f k * u k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf' : ∀ a b : Fin (n + 1), a ≤ b →
        f b.castSucc ≤ f a.castSucc := by
      intro a b hab
      exact hf a.castSucc b.castSucc hab
    have hu' : ∀ i : Fin (n + 1),
        0 ≤ ∑ k ∈ Finset.Iic i, u k.castSucc := by
      intro i
      simpa only [Fin.sum_Iic_castSucc] using hu i.castSucc
    have hs : 0 ≤ ∑ k : Fin (n + 1), u k.castSucc := by
      simpa only [prefix_last_eq_sum] using hu' (Fin.last n)
    have hbound := ih (fun i => f i.castSucc) (fun i => u i.castSucc) hf' hu'
    have hmono : f (Fin.last (n + 1)) ≤ f (Fin.last n).castSucc :=
      hf _ _ (Fin.le_last _)
    have hprod := mul_le_mul_of_nonneg_right hmono hs
    rw [Fin.sum_univ_castSucc u, Fin.sum_univ_castSucc (fun k => f k * u k), mul_add]
    exact add_le_add (hprod.trans hbound) le_rfl


theorem solution {N : ℕ} (f u : Fin (N + 1) → ℝ)
    (hf : ∀ a b, a ≤ b → f b ≤ f a)
    (hu : ∀ i, 0 ≤ ∑ k ∈ Finset.Iic i, u k) (i : Fin (N + 1)) :
    f i * ∑ k ∈ Finset.Iic i, u k ≤ ∑ k ∈ Finset.Iic i, f k * u k := by
  have hi : i.val + 1 ≤ N + 1 := Nat.succ_le_of_lt i.isLt
  have he : (Fin.last i.val).castLE hi = i := by apply Fin.ext; rfl
  have hf' : ∀ a b : Fin (i.val + 1), a ≤ b →
      f (b.castLE hi) ≤ f (a.castLE hi) := by
    intro a b hab
    exact hf (a.castLE hi) (b.castLE hi) hab
  have hu' : ∀ j : Fin (i.val + 1),
      0 ≤ ∑ k ∈ Finset.Iic j, u (k.castLE hi) := by
    intro j
    simpa only [Fin.sum_Iic_castLE] using hu (j.castLE hi)
  have hb := weighted_sum_lower_bound i.val
    (fun k => f (k.castLE hi)) (fun k => u (k.castLE hi)) hf' hu'
  have hsumu : (∑ k : Fin (i.val + 1), u (k.castLE hi)) =
      ∑ k ∈ Finset.Iic i, u k := by
    calc
      _ = ∑ k ∈ Finset.Iic (Fin.last i.val), u (k.castLE hi) :=
        (prefix_last_eq_sum _).symm
      _ = ∑ k ∈ Finset.Iic ((Fin.last i.val).castLE hi), u k :=
        (Fin.sum_Iic_castLE hi u (Fin.last i.val)).symm
      _ = _ := by rw [he]
  have hsumfu : (∑ k : Fin (i.val + 1), f (k.castLE hi) * u (k.castLE hi)) =
      ∑ k ∈ Finset.Iic i, f k * u k := by
    calc
      _ = ∑ k ∈ Finset.Iic (Fin.last i.val), f (k.castLE hi) * u (k.castLE hi) :=
        (prefix_last_eq_sum _).symm
      _ = ∑ k ∈ Finset.Iic ((Fin.last i.val).castLE hi), f k * u k :=
        (Fin.sum_Iic_castLE hi (fun k => f k * u k) (Fin.last i.val)).symm
      _ = _ := by rw [he]
  simpa only [he, hsumu, hsumfu] using hb
