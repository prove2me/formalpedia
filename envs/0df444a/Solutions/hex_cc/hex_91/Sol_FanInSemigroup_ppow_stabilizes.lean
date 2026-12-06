-- Prove2me | solution 1 for FanInSemigroup.ppow_stabilizes
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T00:12:06.668391+00:00
-- url     : https://prove2.me/submissions/79d1db09-37e2-40d9-a9b8-c89833644285

import Definitions.hex_9b.hex_c3.Def_FanInSemigroup_wordProd
import Definitions.hex_f2.hex_ff.Def_FanInSemigroup_IsGroupfree

namespace FanInSemigroup.PpowStab

variable {S : Type*} [Semigroup S]

/-- `P b k = b^(k+1)`. -/
def P (b : S) (k : ℕ) : S := wordProd b (List.replicate k b)

lemma P_zero (b : S) : P b 0 = b := rfl

lemma P_succ (b : S) (k : ℕ) : P b (k + 1) = P b k * b := by
  simp [P, wordProd, List.replicate_succ', List.foldl_append]

lemma P_mul (b : S) (j k : ℕ) : P b j * P b k = P b (j + k + 1) := by
  induction k with
  | zero => rw [P_zero, P_succ]
  | succ k ih =>
    rw [P_succ, ← mul_assoc, ih, ← P_succ]
    exact congrArg _ (by omega)

lemma P_stab (b : S) (c p : ℕ) (hp : P b (c + p) = P b c) :
    ∀ k, c ≤ k → ∀ K, P b (k + p * K) = P b k := by
  have h1 : ∀ k, c ≤ k → P b (k + p) = P b k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hp
    | succ k _ ih => rw [show k + 1 + p = (k + p) + 1 by omega, P_succ, ih, P_succ]
  intro k hk K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show k + p * (K + 1) = (k + p * K) + p by ring, h1 _ (by omega), ih]

end FanInSemigroup.PpowStab

open FanInSemigroup FanInSemigroup.PpowStab in
theorem solution {S : Type*} [Semigroup S] [Finite S] (hS : IsGroupfree S) (n : ℕ)
    (hn : Nat.card S < n) (b : S) (m : ℕ+) (hm : n < m) : ppow b m = ppow b (m + 1) := by
  set N := Nat.card S
  -- pigeonhole on b^1, …, b^(N+1)
  obtain ⟨i, j, hij, hP⟩ : ∃ i j : ℕ, i < j ∧ j ≤ N ∧ P b i = P b j := by
    have := Fintype.ofFinite S
    obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun x : Fin (N + 1) => P b x.val) (by simp [N, Nat.card_eq_fintype_card])
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
    · exact ⟨x, y, h, by omega, hf⟩
    · exact ⟨y, x, h, by omega, hf.symm⟩
  obtain ⟨hjN, hP⟩ := hP
  set c := i
  set p := j - i
  have hp1 : 1 ≤ p := by omega
  have per := P_stab b c p (by rw [show c + p = j by omega]; exact hP.symm)
  set q := p * (c + 1)
  have hq : c + 1 ≤ q := Nat.le_mul_of_pos_left _ hp1
  set E := q - 1
  have hE : c ≤ E := by omega
  set H : Set S := {x | ∃ k, c ≤ k ∧ x = P b k}
  have hid : ∀ k, c ≤ k → P b E * P b k = P b k := by
    intro k hk
    rw [P_mul, show E + k + 1 = k + p * (c + 1) by omega, per k hk]
  have hgrp : P b (E + 1) = P b E := by
    by_contra hne
    apply hS
    refine ⟨H, P b E, ⟨E, hE, rfl⟩, ?_, ?_, ?_, ⟨P b (E + 1), ⟨E + 1, by omega, rfl⟩, hne⟩⟩
    · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
      exact ⟨k + l + 1, by omega, P_mul b k l⟩
    · rintro _ ⟨k, hk, rfl⟩
      refine ⟨hid k hk, ?_⟩
      rw [P_mul, add_comm k E, ← P_mul, hid k hk]
    · rintro _ ⟨k, hk, rfl⟩
      have hr : k + 1 ≤ p * (k + 1) := Nat.le_mul_of_pos_left _ hp1
      refine ⟨P b (E + p * (k + 1) - k - 1), ⟨_, by omega, rfl⟩, ?_, ?_⟩
      · rw [P_mul, show k + (E + p * (k + 1) - k - 1) + 1 = E + p * (k + 1) by omega,
          per E hE]
      · rw [P_mul, show E + p * (k + 1) - k - 1 + k + 1 = E + p * (k + 1) by omega,
          per E hE]
  have htail : ∀ t, E ≤ t → P b (t + 1) = P b t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hgrp
    | succ t _ ih => rw [P_succ b (t + 1), ih, ← P_succ, ih]
  have hstab : ∀ k, c ≤ k → P b (k + 1) = P b k := by
    intro k hk
    have hr : E + 1 ≤ p * (E + 1) := Nat.le_mul_of_pos_left _ hp1
    rw [← per k hk (E + 1), ← per (k + 1) (by omega) (E + 1),
      show k + 1 + p * (E + 1) = (k + p * (E + 1)) + 1 by ring, htail _ (by omega)]
  have hm' : ppow b (m + 1) = P b (m.natPred + 1) := by
    simp only [ppow, P]; congr 2
    simp [PNat.natPred]; omega
  rw [hm', hstab _ (by simp [PNat.natPred]; omega)]
  rfl
