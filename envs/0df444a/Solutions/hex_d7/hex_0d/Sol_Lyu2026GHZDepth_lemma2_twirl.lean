-- Prove2me | solution 1 for Lyu2026GHZDepth.lemma2_twirl
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T20:34:42.664695+00:00
-- url     : https://prove2.me/submissions/6c8a45dc-0aa2-4041-bace-6da5e98a87e4

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib
set_option autoImplicit false

namespace Lyu2026GHZDepth
open Finset

/-- weight of a position: `[u] + 3 [v]` in `ZMod 4`. -/
def wt4 (a b : Bool) : ZMod 4 := (if a then 1 else 0) + 3 * (if b then 1 else 0)

theorem wt4_self (a : Bool) : wt4 a a = 0 := by cases a <;> decide

theorem wt4_eq (a b a' b' : Bool) (h : wt4 a b = wt4 a' b') :
    (a = b ∧ a' = b') ∨ (a = a' ∧ b = b') := by
  revert h; cases a <;> cases b <;> cases a' <;> cases b' <;> decide

theorem I_pow_mod4 (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem I_pow_val_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, ← I_pow_mod4, pow_add]

theorem I_pow_val_ne_one (d : ZMod 4) (hd : d ≠ 0) : Complex.I ^ d.val ≠ 1 := by
  have hk : d.val < 4 := ZMod.val_lt d
  have hk0 : d.val ≠ 0 := fun h => hd ((ZMod.val_eq_zero d).1 h)
  generalize d.val = k at hk hk0 ⊢
  interval_cases k
  · exact absurd rfl hk0
  · simp [Complex.ext_iff]
  · rw [Complex.I_sq]; norm_num
  · rw [pow_succ, Complex.I_sq]; simp [Complex.ext_iff]

theorem exp_eq {N : ℕ} (u v : Str N) (θ : Fin N → ZMod 4) :
    Complex.I ^ (∑ j, (θ j).val * (if u j then 1 else 0) + ∑ j, (θ j).val * 3 * (if v j then 1 else 0))
      = Complex.I ^ (∑ j, θ j * wt4 (u j) (v j)).val := by
  rw [I_pow_mod4]
  congr 1
  rw [← ZMod.val_natCast]
  congr 1
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id, wt4, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sum_delta {N : ℕ} (w : Fin N → ZMod 4) (j j' : Fin N) :
    ∑ k, (Pi.single j (1 : ZMod 4) - Pi.single j' 1 : Fin N → ZMod 4) k * w k = w j - w j' := by
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem charsum_zero {N : ℕ} (w : Fin N → ZMod 4) (j j' : Fin N) (hne : w j ≠ w j') :
    ∑ θ ∈ Finset.univ.filter (fun θ : Fin N → ZMod 4 => ∑ k, θ k = 0),
      Complex.I ^ (∑ k, θ k * w k).val = 0 := by
  set δ : Fin N → ZMod 4 := Pi.single j 1 - Pi.single j' 1 with hδ
  set S := ∑ θ ∈ Finset.univ.filter (fun θ : Fin N → ZMod 4 => ∑ k, θ k = 0),
      Complex.I ^ (∑ k, θ k * w k).val with hS
  have hsumδ : ∑ k, δ k = 0 := by
    simp [hδ, Finset.sum_sub_distrib]
  have hshift : S * Complex.I ^ (w j - w j').val = S := by
    rw [hS, Finset.sum_mul]
    refine Finset.sum_equiv (Equiv.addRight δ) (fun θ => ?_) (fun θ _ => ?_)
    · simp [Finset.sum_add_distrib, hsumδ]
    · simp only [Equiv.coe_addRight, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [I_pow_val_add, hδ, sum_delta]
  have hc : Complex.I ^ (w j - w j').val ≠ 1 := I_pow_val_ne_one _ (sub_ne_zero.2 hne)
  have : S * (1 - Complex.I ^ (w j - w j').val) = 0 := by rw [mul_sub, mul_one, hshift, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h).symm hc

theorem nonconst_of_not {N : ℕ} (hN : 1 ≤ N) (u v : Str N)
    (hc : ¬ (u = v ∨ (u = zeroStr N ∧ v = oneStr N) ∨ (u = oneStr N ∧ v = zeroStr N))) :
    ∃ j j', wt4 (u j) (v j) ≠ wt4 (u j') (v j') := by
  by_contra hcon
  push Not at hcon
  apply hc
  set j0 : Fin N := ⟨0, hN⟩
  have hall : ∀ j, (u j = v j ∧ u j0 = v j0) ∨ (u j = u j0 ∧ v j = v j0) :=
    fun j => wt4_eq _ _ _ _ (hcon j j0)
  by_cases h0 : u j0 = v j0
  · left
    funext j
    rcases hall j with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact h
    · rw [h1, h2, h0]
  · have hall' : ∀ j, u j = u j0 ∧ v j = v j0 := fun j => by
      rcases hall j with ⟨-, h⟩ | h
      · exact absurd h h0
      · exact h
    right
    cases hu : u j0 <;> cases hv : v j0 <;> rw [hu, hv] at h0
    · exact absurd rfl h0
    · left
      exact ⟨funext fun j => by rw [(hall' j).1, hu]; rfl, funext fun j => by rw [(hall' j).2, hv]; rfl⟩
    · right
      exact ⟨funext fun j => by rw [(hall' j).1, hu]; rfl, funext fun j => by rw [(hall' j).2, hv]; rfl⟩
    · exact absurd rfl h0

theorem lin_zero_of_cond {N : ℕ} (u v : Str N)
    (hc : u = v ∨ (u = zeroStr N ∧ v = oneStr N) ∨ (u = oneStr N ∧ v = zeroStr N))
    (θ : Fin N → ZMod 4) (hθ : ∑ k, θ k = 0) : ∑ k, θ k * wt4 (u k) (v k) = 0 := by
  rcases hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h; simp [wt4_self]
  · subst h1; subst h2
    have : ∀ k, wt4 (zeroStr N k) (oneStr N k) = 3 := fun k => by simp only [zeroStr, oneStr]; decide
    simp only [this, ← Finset.sum_mul, hθ, zero_mul]
  · subst h1; subst h2
    have : ∀ k, wt4 (oneStr N k) (zeroStr N k) = 1 := fun k => by simp only [zeroStr, oneStr]; decide
    simp only [this, mul_one, hθ]

theorem lemma2_twirl_arch {N : ℕ} (hN : 1 ≤ N) (σ : Op N) (u v : Str N) :
    twirl σ u v =
      if u = v ∨ (u = zeroStr N ∧ v = oneStr N) ∨ (u = oneStr N ∧ v = zeroStr N) then σ u v
      else 0 := by
  unfold twirl
  set G := Finset.univ.filter (fun θ : Fin N → ZMod 4 => ∑ j, θ j = 0) with hG
  have h0G : (0 : Fin N → ZMod 4) ∈ G := by simp [hG]
  have hcard : (G.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨0, h0G⟩).ne'
  rw [← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun θ _ => exp_eq u v θ]
  split_ifs with hc
  · have : ∑ θ ∈ G, Complex.I ^ (∑ j, θ j * wt4 (u j) (v j)).val = G.card := by
      rw [Finset.sum_congr rfl fun θ hθ => by
        rw [lin_zero_of_cond u v hc θ (Finset.mem_filter.1 hθ).2, ZMod.val_zero, pow_zero]]
      simp
    rw [this]; field_simp
  · obtain ⟨j, j', hne⟩ := nonconst_of_not hN u v hc
    rw [charsum_zero (fun k => wt4 (u k) (v k)) j j' hne]
    simp

end Lyu2026GHZDepth

open Finset

open Lyu2026GHZDepth in
theorem solution {N : ℕ} (hN : 1 ≤ N) (σ : Op N) (u v : Str N) :
    twirl σ u v =
      if u = v ∨ (u = zeroStr N ∧ v = oneStr N) ∨ (u = oneStr N ∧ v = zeroStr N) then σ u v
      else 0 :=
  Lyu2026GHZDepth.lemma2_twirl_arch hN σ u v
