-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_25_unary_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:22:45.91866+00:00
-- url     : https://prove2.me/submissions/e60361f2-fde9-42f2-95f2-4fb6b51dcd52

import Mathlib

set_option autoImplicit false

theorem solution {n : ℕ} (f : (Fin n → Bool) → ℂ) (a b m : Fin n) (hab : a ≠ b)
    (ham : a ≠ m) (hbm : b ≠ m)
    (hZ : ∀ x, f x ≠ 0 → x a ≠ x m ∧ x b ≠ x m) :
    (∀ (s : ℂ) (x : Fin n → Bool),
      f (Function.update (Function.update x a false) b false) -
          s * f (Function.update (Function.update x a true) b true) =
        (if x m then 1 else -s) *
          f (Function.update (Function.update x a (!x m)) b (!x m))) ∧
    (∀ s : ℂ, s ≠ 0 →
      ((∃ x : Fin n → Bool, f (Function.update (Function.update x a false) b false) -
          s * f (Function.update (Function.update x a true) b true) ≠ 0) ↔
        ∃ x : Fin n → Bool, f x ≠ 0)) := by
  have hma : m ≠ a := Ne.symm ham
  have hmb : m ≠ b := Ne.symm hbm
  have hupd_m : ∀ (x : Fin n → Bool) (c : Bool),
      Function.update (Function.update x a c) b c m = x m := by
    intro x c; rw [Function.update_of_ne hmb, Function.update_of_ne hma]
  have hupd_a : ∀ (x : Fin n → Bool) (c : Bool),
      Function.update (Function.update x a c) b c a = c := by
    intro x c; rw [Function.update_of_ne hab, Function.update_self]
  have kill : ∀ (x : Fin n → Bool) (c : Bool), c = x m →
      f (Function.update (Function.update x a c) b c) = 0 := by
    intro x c hc
    by_contra h
    apply (hZ _ h).1
    rw [hupd_a, hupd_m, hc]
  have formula : ∀ (s : ℂ) (x : Fin n → Bool),
      f (Function.update (Function.update x a false) b false) -
          s * f (Function.update (Function.update x a true) b true) =
        (if x m then 1 else -s) *
          f (Function.update (Function.update x a (!x m)) b (!x m)) := by
    intro s x
    rcases hx : x m with _ | _
    · rw [kill x false hx.symm]; simp
    · rw [kill x true hx.symm]; simp
  refine ⟨formula, ?_⟩
  intro s hs
  constructor
  · rintro ⟨x, hx⟩
    rw [formula] at hx
    exact ⟨_, right_ne_zero_of_mul hx⟩
  · rintro ⟨z, hz⟩
    -- `z` is the lift of its own residual string
    have hzm := (hZ z hz).1
    have hzb := (hZ z hz).2
    have hza : z a = !z m := by revert hzm; cases z a <;> cases z m <;> simp
    have hzb' : z b = !z m := by revert hzb; cases z b <;> cases z m <;> simp
    refine ⟨z, ?_⟩
    rw [formula]
    have hself : Function.update (Function.update z a (!z m)) b (!z m) = z := by
      have e : Function.update (Function.update z a (!z m)) b (!z m) =
          Function.update (Function.update z a (z a)) b (z b) := by rw [hza, hzb']
      rw [e, Function.update_eq_self, Function.update_eq_self]
    rw [hself]
    refine mul_ne_zero ?_ hz
    split_ifs
    · exact one_ne_zero
    · exact neg_ne_zero.mpr hs
