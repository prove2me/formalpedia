-- Prove2me | solution 1 for KarpovKarabekyan2026.exchange_lemma
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T09:12:44.636473+00:00
-- url     : https://prove2.me/submissions/def61d79-a37e-42bf-9b11-109896bec237

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

set_option autoImplicit false

open Finset

namespace KKExchangeAux

/-- The paper's four-block permutation (0-indexed), with `β = 4c + 2`, `h = 4c + 2 + 2e`
(so `b = β / 2 = 2c + 1`). -/
def K (c e t : ℕ) : ℕ :=
  if t < 2 * c + 1 then t + 2 * c + 1 + 4 * e
  else if t < 2 * c + 1 + 2 * e then t - (2 * c + 1)
  else if t < 6 * c + 3 + 2 * e then t + 2 * c + 1 + 2 * e
  else t - (6 * c + 3)

lemma K_cases (c e t : ℕ) :
    (t < 2 * c + 1 ∧ K c e t = t + 2 * c + 1 + 4 * e) ∨
    (2 * c + 1 ≤ t ∧ t < 2 * c + 1 + 2 * e ∧ K c e t + (2 * c + 1) = t) ∨
    (2 * c + 1 + 2 * e ≤ t ∧ t < 6 * c + 3 + 2 * e ∧ K c e t = t + 2 * c + 1 + 2 * e) ∨
    (6 * c + 3 + 2 * e ≤ t ∧ K c e t + (6 * c + 3) = t) := by
  unfold K
  by_cases h1 : t < 2 * c + 1
  · exact Or.inl ⟨h1, by rw [if_pos h1]⟩
  by_cases h2 : t < 2 * c + 1 + 2 * e
  · exact Or.inr (Or.inl ⟨by omega, h2, by rw [if_neg h1, if_pos h2]; omega⟩)
  by_cases h3 : t < 6 * c + 3 + 2 * e
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, by rw [if_neg h1, if_neg h2, if_pos h3]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by rw [if_neg h1, if_neg h2, if_neg h3]; omega⟩))

lemma card_eq_ite {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (c : Prop) [Decidable c]
    (t0 : ℕ) (ht0 : c → t0 < n) (hiff : ∀ t : Fin n, P t ↔ (c ∧ t.val = t0)) :
    (univ.filter P).card = if c then 1 else 0 := by
  split_ifs with hc
  · rw [Finset.card_eq_one]
    refine ⟨⟨t0, ht0 hc⟩, ?_⟩
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hiff, Fin.ext_iff]
    exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ hP
    exact hc ((hiff t).mp hP).1

lemma case1 (α β h : ℕ) (hα : α % 4 = 2) (hβ : β % 4 = 2) (hsum : α + β = 2 * h)
    (hle : β ≤ h) :
    ∃ κ : Equiv.Perm (Fin (2 * h)), (∀ t : Fin (2 * h), Odd (((t : ℕ) + 1) + ((κ t : ℕ) + 1))) ∧
      ∀ v : ℕ, (univ.filter (fun t : Fin (2 * h) =>
          (((t : ℕ) + 1) + ((κ t : ℕ) + 1) + 1) / 2 = v)).card =
        (if (β + 6) / 4 ≤ v ∧ v < (β + 6) / 4 + α then 1 else 0) +
        (if (β + 6) / 4 + α - h / 2 ≤ v ∧ v < (β + 6) / 4 + α - h / 2 + β then 1 else 0) := by
  obtain ⟨c, rfl⟩ : ∃ c, β = 4 * c + 2 := ⟨β / 4, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, h = 4 * c + 2 + 2 * e := ⟨(h - (4 * c + 2)) / 2, by omega⟩
  obtain rfl : α = 4 * c + 2 + 4 * e := by omega
  have ex : (4 * c + 2 + 6) / 4 = c + 2 := by omega
  have ey : (4 * c + 2 + 6) / 4 + (4 * c + 2 + 4 * e) - (4 * c + 2 + 2 * e) / 2 =
      3 * c + 3 + 3 * e := by omega
  rw [ey, ex]
  have hK_lt : ∀ t : Fin (2 * (4 * c + 2 + 2 * e)), K c e t < 2 * (4 * c + 2 + 2 * e) := by
    intro t; have := t.2
    rcases K_cases c e t with H | H | H | H <;> omega
  have hK_inj : Function.Injective
      (fun t : Fin (2 * (4 * c + 2 + 2 * e)) => (⟨K c e t, hK_lt t⟩ : Fin _)) := by
    intro s t hst
    have e' := congrArg Fin.val hst
    simp only at e'
    apply Fin.ext
    rcases K_cases c e s with H | H | H | H <;> rcases K_cases c e t with H' | H' | H' | H' <;>
      omega
  let κ : Equiv.Perm (Fin (2 * (4 * c + 2 + 2 * e))) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hK_inj)
  have hκ : ∀ t, ((κ t : Fin _) : ℕ) = K c e t := fun _ => rfl
  refine ⟨κ, fun t => ?_, fun v => ?_⟩
  · rw [hκ, Nat.odd_iff]
    rcases K_cases c e t with H | H | H | H <;> omega
  · rw [← Finset.card_filter_add_card_filter_not
      (fun t : Fin (2 * (4 * c + 2 + 2 * e)) =>
        2 * c + 1 + 2 * e ≤ (t : ℕ) ∧ (t : ℕ) < 6 * c + 3 + 2 * e), filter_filter, filter_filter,
      add_comm]
    congr 1
    · apply card_eq_ite _ _ (if v < c + 2 + 2 * e then v + c - 1
        else if v < 3 * c + 3 + 2 * e then v - c - 2 - 2 * e
        else v + 3 * c)
      · intro hc; split_ifs <;> omega
      · intro t
        rw [hκ]
        have := t.2
        rcases K_cases c e t with H | H | H | H <;> split_ifs <;> omega
    · apply card_eq_ite _ _ (v - c - e - 2)
      · intro hc; omega
      · intro t
        rw [hκ]
        have := t.2
        rcases K_cases c e t with H | H | H | H <;> omega

end KKExchangeAux

open KKExchangeAux in
theorem solution (α β h : ℕ) (hα : α % 4 = 2) (hβ : β % 4 = 2) (hsum : α + β = 2 * h) :
    ∃ κ : Equiv.Perm (Fin (2 * h)), (∀ t : Fin (2 * h), Odd (((t : ℕ) + 1) + ((κ t : ℕ) + 1))) ∧
      ∀ v : ℕ, (univ.filter (fun t : Fin (2 * h) =>
          (((t : ℕ) + 1) + ((κ t : ℕ) + 1) + 1) / 2 = v)).card =
        (if (β + 6) / 4 ≤ v ∧ v < (β + 6) / 4 + α then 1 else 0) +
        (if (β + 6) / 4 + α - h / 2 ≤ v ∧ v < (β + 6) / 4 + α - h / 2 + β then 1 else 0) := by
  by_cases hle : β ≤ h
  · exact case1 α β h hα hβ hsum hle
  -- reflect the solution for `(β, α)`
  obtain ⟨κs, hodd, hcount⟩ := case1 β α h hβ hα (by omega) (by omega)
  refine ⟨(Fin.revPerm.trans κs).trans Fin.revPerm, fun t => ?_, fun v => ?_⟩
  · have := hodd (Fin.rev t)
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev] at this ⊢
    rw [Nat.odd_iff] at this ⊢
    have := t.2
    have := (κs (Fin.rev t)).2
    omega
  · have key : (univ.filter (fun t : Fin (2 * h) => (((t : ℕ) + 1) +
        (((((Fin.revPerm.trans κs).trans Fin.revPerm) t : Fin (2 * h)) : ℕ) + 1) + 1) / 2 = v)).card
        = (univ.filter (fun s : Fin (2 * h) =>
          (((s : ℕ) + 1) + ((κs s : ℕ) + 1) + 1) / 2 = 2 * h + 2 - v)).card := by
      apply Finset.card_equiv Fin.revPerm
      intro t
      simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply, Fin.revPerm_apply,
        Fin.val_rev]
      have := t.2
      have := (κs (Fin.rev t)).2
      have := hodd (Fin.rev t)
      rw [Nat.odd_iff, Fin.val_rev] at this
      omega
    rw [key, hcount, add_comm]
    congr 1 <;> split_ifs <;> omega
