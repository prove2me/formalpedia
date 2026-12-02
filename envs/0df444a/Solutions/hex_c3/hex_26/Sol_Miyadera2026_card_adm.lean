-- Prove2me | solution 1 for Miyadera2026.card_adm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:01:18.456926+00:00
-- url     : https://prove2.me/submissions/be5763af-1eee-4e48-b7ac-dc13d32f926b

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Data.Fintype.Sum

namespace Miyadera2026

private theorem admissible_cons_iff {n : ℕ} (b : Bool) (f : Fin n → Bool) :
    IsAdmissible (Fin.cons b f) ↔
      IsAdmissible f ∧ ∀ h : 1 < n,
        ¬ (b = f ⟨0, by omega⟩ ∧ f ⟨0, by omega⟩ = f ⟨1, h⟩) := by
  let g : Fin (n + 1) → Bool := Fin.cons b f
  change IsAdmissible g ↔ _
  constructor
  · intro hg
    constructor
    · intro j h
      have hj := hg j.succ (show j.val + 1 + 2 < n + 1 by omega)
      change ¬ (g j.succ = g (Fin.succ ⟨j.val + 1, by omega⟩) ∧
        g (Fin.succ ⟨j.val + 1, by omega⟩) = g (Fin.succ ⟨j.val + 2, h⟩)) at hj
      simpa only [g, Fin.cons_succ] using hj
    · intro h
      have h0 := hg 0 (show 0 + 2 < n + 1 by omega)
      change ¬ (g 0 = g (Fin.succ ⟨0, by omega⟩) ∧
        g (Fin.succ ⟨0, by omega⟩) = g (Fin.succ ⟨1, h⟩)) at h0
      simpa only [g, Fin.cons_zero, Fin.cons_succ] using h0
  · rintro ⟨hf, hhead⟩ j
    cases j using Fin.cases with
    | zero =>
      intro h
      change 0 + 2 < n + 1 at h
      have hn : 1 < n := by omega
      change ¬ (g 0 = g (Fin.succ ⟨0, by omega⟩) ∧
        g (Fin.succ ⟨0, by omega⟩) = g (Fin.succ ⟨1, hn⟩))
      simpa only [g, Fin.cons_zero, Fin.cons_succ] using hhead hn
    | succ j =>
      intro h
      change j.val + 1 + 2 < n + 1 at h
      have hj : j.val + 2 < n := by omega
      change ¬ (g j.succ = g (Fin.succ ⟨j.val + 1, by omega⟩) ∧
        g (Fin.succ ⟨j.val + 1, by omega⟩) = g (Fin.succ ⟨j.val + 2, hj⟩))
      simpa only [g, Fin.cons_succ] using hf j hj

private theorem admissible_tail {n : ℕ} {f : Fin (n + 1) → Bool}
    (hf : IsAdmissible f) : IsAdmissible (Fin.tail f) := by
  have hcons : IsAdmissible (Fin.cons (f 0) (Fin.tail f)) := by simpa only [Fin.cons_self_tail]
  exact ((admissible_cons_iff _ _).mp hcons).1

private abbrev AdmissibleKeys (n : ℕ) := {f : Fin n → Bool // IsAdmissible f}

private def prependOpposite {n : ℕ} (f : AdmissibleKeys (n + 1)) : AdmissibleKeys (n + 2) :=
  ⟨Fin.cons (!f.val 0) f.val, (admissible_cons_iff _ _).mpr
    ⟨f.property, fun _ h => (Bool.not_eq_self (f.val 0)).mp h.1⟩⟩

private def prependPair {n : ℕ} (f : AdmissibleKeys (n + 1)) : AdmissibleKeys (n + 3) :=
  ⟨Fin.cons (!f.val 0) (prependOpposite f).val, (admissible_cons_iff _ _).mpr
    ⟨(prependOpposite f).property, by
      intro _ hx
      have hsame : (prependOpposite f).val 0 = (prependOpposite f).val (Fin.succ 0) := hx.2
      simp only [prependOpposite, Fin.cons_zero, Fin.cons_succ, Bool.not_eq_self] at hsame⟩⟩

/-- Deleting the first run leaves a nonempty key, whose first bit determines the deleted bit. -/
private def splitFirstRun (n : ℕ) :
    AdmissibleKeys (n + 3) ≃ AdmissibleKeys (n + 2) ⊕ AdmissibleKeys (n + 1) where
  toFun f :=
    if f.val 0 = Fin.tail f.val 0 then
      .inr ⟨Fin.tail (Fin.tail f.val), admissible_tail (admissible_tail f.property)⟩
    else
      .inl ⟨Fin.tail f.val, admissible_tail f.property⟩
  invFun := Sum.elim prependOpposite prependPair
  left_inv f := by
    apply Subtype.ext
    by_cases h : f.val 0 = Fin.tail f.val 0
    · simp only [h, if_true, Sum.elim_inr, prependPair, prependOpposite]
      have htriple := f.property 0 (show 0 + 2 < n + 3 by omega)
      change ¬ (f.val 0 = Fin.tail f.val 0 ∧
        Fin.tail f.val 0 = Fin.tail (Fin.tail f.val) 0) at htriple
      have hbit : (!Fin.tail (Fin.tail f.val) 0) = Fin.tail f.val 0 :=
        Bool.not_eq_iff.mpr (fun heq => htriple ⟨h, heq.symm⟩)
      rw [hbit, Fin.cons_self_tail, ← h, Fin.cons_self_tail]
    · simp only [if_neg h, Sum.elim_inl, prependOpposite]
      have hbit : (!Fin.tail f.val 0) = f.val 0 := Bool.not_eq_iff.mpr (Ne.symm h)
      rw [hbit, Fin.cons_self_tail]
  right_inv s := by
    cases s with
    | inl f => simp [prependOpposite]
    | inr f => simp [prependPair, prependOpposite]

private theorem card_admissibleKeys (n : ℕ) : Fintype.card (AdmissibleKeys n) = (adm n).card := by
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun f => by simp [adm])

private theorem card_adm_recurrence (n : ℕ) :
    (adm (n + 3)).card = (adm (n + 2)).card + (adm (n + 1)).card := by
  simpa only [Fintype.card_sum, card_admissibleKeys] using Fintype.card_congr (splitFirstRun n)

theorem card_adm (n : ℕ) (hn : 1 ≤ n) : (adm n).card = 2 * Nat.fib (n + 1) := by
  have hsmall (k : ℕ) (hk : k ≤ 2) : adm k = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro f _ j hj
    omega
  have hcount (k : ℕ) : (adm (k + 1)).card = 2 * Nat.fib (k + 2) := by
    induction k using Nat.twoStepInduction with
    | zero => rw [hsmall 1 (by decide)]; decide
    | one => rw [hsmall 2 (by decide)]; decide
    | more k ih₁ ih₂ =>
      change (adm (k + 3)).card = 2 * Nat.fib ((k + 2) + 2)
      rw [card_adm_recurrence, ih₂, ih₁, Nat.fib_add_two (n := k + 2), Nat.mul_add]
      exact Nat.add_comm _ _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hcount k

end Miyadera2026

open Miyadera2026 in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (Miyadera2026.adm n).card = 2 * Nat.fib (n + 1) :=
  Miyadera2026.card_adm n hn
