-- Prove2me | solution 1 for ITPIRPreproc.MatchVec.activation_codes_at_pow_two
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:12:37.554152+00:00
-- url     : https://prove2.me/submissions/f36b9345-0cad-45b4-9161-1371fadf655c

import Mathlib.Data.Nat.Log
import Definitions.hex_01.hex_76.Def_ITPIRPreproc_MatchVec_ActivationCodeAlgebra

open ITPIRPreproc.MatchVec

private theorem cast_inj_aux {α β : Type} (e : α = β) : Function.Injective (cast e) := by
  cases e
  exact fun _ _ h => h

theorem solution (dim : ℕ → ℕ)
    (u v : ∀ h : ℕ, Fin (2 ^ h) → Fin (dim h) → ZMod 6) (h : ℕ)
    (hd : 0 < dim h) :
    Function.Injective (actEncKey dim u v (2 ^ h)) ∧
      Function.Injective (actEncHint dim u v (2 ^ h)) ∧
      Function.Injective (actEncAns dim u v (2 ^ h)) ∧
      (∀ K, (actEncKey dim u v (2 ^ h) K).length = (h + 1) * dim h) ∧
      (∀ z, (actEncHint dim u v (2 ^ h) z).length = 2 * dim h) ∧
      (∀ z, (actEncAns dim u v (2 ^ h) z).length = 2 * dim h) := by
  have hh : Nat.log 2 (2 ^ h) = h := Nat.log_pow (by decide) h
  have hm : 2 ^ Nat.log 2 (2 ^ h) = 2 ^ h := by rw [hh]
  have hd' : 0 < dim (Nat.log 2 (2 ^ h)) := by simpa only [hh] using hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [actEncKey, dif_pos hm] at hab
    exact cast_inj_aux _ (encActKeyRaw_injective hd' hab)
  · intro a b hab
    simp only [actEncHint, dif_pos hm] at hab
    exact cast_inj_aux _ (encF3Vec_injective hab)
  · intro a b hab
    simp only [actEncAns, dif_pos hm] at hab
    exact cast_inj_aux _ (encF3Vec_injective hab)
  · intro K
    simp only [actEncKey, dif_pos hm, encActKeyRaw_length]
    rw [hh]
  · intro z
    simp only [actEncHint, dif_pos hm, encF3Vec_length]
    rw [hh]
  · intro z
    simp only [actEncAns, dif_pos hm, encF3Vec_length]
    rw [hh]

