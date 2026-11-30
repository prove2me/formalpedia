-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.compatible_random_walks
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:05:21.094499+00:00
-- url     : https://prove2.me/submissions/efbc9b1b-7263-4a63-83c4-fae8cc5474e7

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

namespace RamanujanLiftTower136.Tower.RW136

theorem path_proj {V W : Type} {d : ℕ} (f : Fin d → V → V) (g : Fin d → W → W) (ρ : W → V)
    (hc : ∀ j v, ρ (g j v) = f j (ρ v)) (js : List (Fin d)) (v : W) :
    ρ (js.foldl (fun x j => g j x) v) = js.foldl (fun x j => f j x) (ρ v) := by
  induction js generalizing v with
  | nil => rfl
  | cons j js ih => simp only [List.foldl_cons]; rw [ih, hc]

theorem walk_iter {V W : Type} {d : ℕ} (f : Fin d → V → V) (g : Fin d → W → W) (ρ : W → V)
    (hc : ∀ j v, ρ (g j v) = f j (ρ v)) (k : ℕ) (h : V → ℝ) :
    (fun H : W → ℝ => fun v => (∑ j, H (g j v)) / d)^[k] (h ∘ ρ) =
      ((fun H : V → ℝ => fun t => (∑ j, H (f j t)) / d)^[k] h) ∘ ρ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext v
    simp only [Function.comp, hc]

theorem fiber_two (n : ℕ) (y : ZMod (2 ^ n)) :
    (Finset.univ.filter (fun x : ZMod (2 ^ (n + 1)) =>
      ZMod.castHom (pow_dvd_pow 2 n.le_succ) (ZMod (2 ^ n)) x = y)).card = 2 := by
  set φ := (ZMod.castHom (pow_dvd_pow 2 n.le_succ) (ZMod (2 ^ n))).toAddMonoidHom with hφ
  have hsurj : Function.Surjective φ := ZMod.castHom_surjective (pow_dvd_pow 2 n.le_succ)
  have hall : ∀ z : ZMod (2 ^ n), (Finset.univ.filter (fun x : ZMod (2 ^ (n + 1)) => φ x = z)).card =
      (Finset.univ.filter (fun x : ZMod (2 ^ (n + 1)) => φ x = 0)).card := fun z =>
    AddMonoidHom.card_fiber_eq_of_mem_range φ (hsurj z) (hsurj 0)
  have htot : (Finset.univ : Finset (ZMod (2 ^ (n + 1)))).card =
      ∑ z : ZMod (2 ^ n), (Finset.univ.filter (fun x : ZMod (2 ^ (n + 1)) => φ x = z)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  simp only [hall, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at htot
  have h2 : (Finset.univ.filter (fun x : ZMod (2 ^ (n + 1)) => φ x = 0)).card = 2 := by
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    have e : 2 ^ n * 2 = 2 ^ n * (Finset.univ.filter (fun x : ZMod (2 ^ (n + 1)) => φ x = 0)).card := by
      rw [← pow_succ]; exact htot
    exact (Nat.eq_of_mul_eq_mul_left hpos e).symm
  exact (hall y).trans h2

end RamanujanLiftTower136.Tower.RW136

open RamanujanLiftTower136.Tower.RW136 in
theorem solution :
    (∀ {V W : Type} {d : ℕ} (f : Fin d → V → V) (g : Fin d → W → W) (ρ : W → V),
      (∀ j v, ρ (g j v) = f j (ρ v)) →
      (∀ (js : List (Fin d)) (v : W),
        ρ (js.foldl (fun x j => g j x) v) = js.foldl (fun x j => f j x) (ρ v)) ∧
      (∀ (k : ℕ) (h : V → ℝ),
        (fun H : W → ℝ => fun v => (∑ j, H (g j v)) / d)^[k] (h ∘ ρ) =
          ((fun H : V → ℝ => fun t => (∑ j, H (f j t)) / d)^[k] h) ∘ ρ)) ∧
    (∀ (n : ℕ) (y : ZMod (2 ^ n)),
      (Finset.univ.filter (fun x : ZMod (2 ^ (n + 1)) =>
        ZMod.castHom (pow_dvd_pow 2 n.le_succ) (ZMod (2 ^ n)) x = y)).card = 2) :=
  ⟨fun f g ρ hc => ⟨path_proj f g ρ hc, walk_iter f g ρ hc⟩, fiber_two⟩
