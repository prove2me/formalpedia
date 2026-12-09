-- Prove2me | solution 1 for ConjDurCodes.covering_radius_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:31:01.225977+00:00
-- url     : https://prove2.me/submissions/8ebb0717-64c8-4cd1-91fd-7e1dc8e05bd9

import Definitions.hex_1f.hex_ba.Def_conj_dur_codes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open ConjDurCodes

theorem cov_upper_aux (m : Nat) (hm : 3 ≤ m)
    (s : Fin (m + 1) → ZMod 2) :
    ∃ p : Fin (2 ^ m) → Bool, ConjDurCodes.weight m p ≤ 2 ∧ ConjDurCodes.syndrome m p = s := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  -- syndrome and weight of the indicator of a finset
  have hsyn : ∀ T : Finset (Fin (2 ^ m)),
      syndrome m (fun j => decide (j ∈ T)) = ∑ j ∈ T, col m j := by
    intro T
    simp only [syndrome, decide_eq_true_eq]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hwt : ∀ T : Finset (Fin (2 ^ m)), weight m (fun j => decide (j ∈ T)) = T.card := by
    intro T
    simp only [weight, decide_eq_true_eq]
    congr 1
    ext j; simp
  -- the bit-pattern encoded by column j
  let B : Fin (2 ^ m) → ℕ := fun j => if j.val < 2 ^ m - 1 then j.val + 1 else 0
  have hB_lt : ∀ j, B j < 2 ^ m := by
    intro j; simp only [B]; split_ifs <;> omega
  have hcolB : ∀ j (i : Fin (m+1)), i.val < m →
      col m j i = if (B j / 2 ^ i.val) % 2 = 1 then 1 else 0 := by
    intro j i hi
    simp only [col, B, hi, if_true]
    split_ifs <;> simp_all
  have hBinj : Function.Injective B := by
    intro j j' h
    simp only [B] at h
    apply Fin.ext
    split_ifs at h <;> omega
  let proj : Fin (2 ^ m) → (Fin m → ZMod 2) := fun j i => col m j (Fin.castSucc i)
  have hinj : Function.Injective proj := by
    intro j j' h
    apply hBinj
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m
    · have := congrFun h ⟨i, hi⟩
      simp only [proj] at this
      rw [hcolB j _ (by simpa using hi), hcolB j' _ (by simpa using hi)] at this
      simp only [Fin.val_castSucc] at this
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have h1 := Nat.mod_two_eq_zero_or_one (B j / 2 ^ i)
      have h2 := Nat.mod_two_eq_zero_or_one (B j' / 2 ^ i)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
    · have hle : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (by have := hB_lt j; omega),
        Nat.testBit_lt_two_pow (by have := hB_lt j'; omega)]
  have hcard : Fintype.card (Fin (2 ^ m)) = Fintype.card (Fin m → ZMod 2) := by
    simp [ZMod.card]
  have hsurj : Function.Surjective proj :=
    ((Fintype.bijective_iff_injective_and_card proj).mpr ⟨hinj, hcard⟩).2
  have hlast : ∀ j, col m j (Fin.last m) = 1 := by
    intro j; simp [col]
  let z : Fin (2 ^ m) := ⟨2 ^ m - 1, by omega⟩
  have hz : ∀ i : Fin m, col m z (Fin.castSucc i) = 0 := by
    intro i; simp [col, z]
  obtain ⟨a, ha⟩ := hsurj (fun i => s (Fin.castSucc i))
  have hacol : ∀ i : Fin m, col m a (Fin.castSucc i) = s (Fin.castSucc i) :=
    fun i => congrFun ha i
  have hc : s (Fin.last m) = 0 ∨ s (Fin.last m) = 1 := by
    generalize s (Fin.last m) = x; fin_cases x
    · left; rfl
    · right; rfl
  rcases hc with hc | hc
  · by_cases haz : a = z
    · refine ⟨fun j => decide (j ∈ (∅ : Finset (Fin (2 ^ m)))), ?_, ?_⟩
      · rw [hwt]; simp
      · rw [hsyn, Finset.sum_empty]
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [hc]
        · rw [← hacol i, haz, hz]; rfl
    · refine ⟨fun j => decide (j ∈ ({a, z} : Finset (Fin (2 ^ m)))), ?_, ?_⟩
      · rw [hwt]; exact (Finset.card_le_two)
      · rw [hsyn, Finset.sum_pair haz]
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Pi.add_apply, hlast, hc]; rfl
        · simp only [Pi.add_apply, hacol, hz, add_zero]
  · refine ⟨fun j => decide (j ∈ ({a} : Finset (Fin (2 ^ m)))), ?_, ?_⟩
    · rw [hwt]; simp
    · rw [hsyn, Finset.sum_singleton]
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [hlast, hc]
      · exact hacol i

theorem cov_sharp_aux (m : Nat) (hm : 3 ≤ m) :
    ∃ s : Fin (m + 1) → ZMod 2, ∀ p : Fin (2 ^ m) → Bool,
      ConjDurCodes.weight m p ≤ 1 → ConjDurCodes.syndrome m p ≠ s := by
  refine ⟨fun i => if i.val = 0 then 1 else 0, ?_⟩
  intro p hp hs
  -- last coordinate of the syndrome is the weight mod 2
  have hlast : syndrome m p (Fin.last m) = (weight m p : ZMod 2) := by
    simp only [syndrome, weight, Finset.sum_apply]
    have : ∀ j, (if p j = true then col m j else 0) (Fin.last m) = if p j = true then (1 : ZMod 2) else 0 := by
      intro j; split_ifs <;> simp [col]
    simp only [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 := congrFun hs (Fin.last m)
  rw [hlast] at h1
  have hne : (Fin.last m).val ≠ 0 := by simp; omega
  simp only [hne, if_false] at h1
  interval_cases hw : weight m p
  · -- weight zero: p is identically false
    have hp0 : ∀ j, p j = false := by
      intro j
      by_contra hj
      have : j ∈ Finset.univ.filter (fun j => p j = true) := by simp; simpa using hj
      have hpos : 0 < weight m p := Finset.card_pos.mpr ⟨j, this⟩
      omega
    have h0 := congrFun hs ⟨0, by omega⟩
    simp [syndrome, hp0] at h0
  · simp at h1

theorem solution (m : ℕ) (hm : 3 ≤ m) :
    (∀ s : Fin (m + 1) → ZMod 2, ∃ p : Fin (2 ^ m) → Bool,
      ConjDurCodes.weight m p ≤ 2 ∧ ConjDurCodes.syndrome m p = s) ∧
    (∃ s : Fin (m + 1) → ZMod 2, ∀ p : Fin (2 ^ m) → Bool,
      ConjDurCodes.weight m p ≤ 1 → ConjDurCodes.syndrome m p ≠ s) :=
  ⟨fun s => cov_upper_aux m hm s, cov_sharp_aux m hm⟩
