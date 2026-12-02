-- Prove2me | solution 1 for BothHardTruthTableBitsForBoundedFaninCodes
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T15:02:00.715074+00:00
-- url     : https://prove2.me/submissions/ded84569-a72f-45af-a778-bd7df506226a

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

private lemma grows (r : ℕ) (h : 8 ≤ r) : 4*r + 18 < 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ]; omega

private lemma countCodes (n : ℕ) (hn : 16 ≤ n) :
    2 * ((16 * (n + (2^n).sqrt + 2)^2)^(2^n).sqrt * (n + (2^n).sqrt + 2)) < 2^(2^n) := by
  let r := n / 2
  let q := 2^r
  let s := (2^n).sqrt
  have hr : 8 ≤ r := by dsimp [r]; omega
  have nn : 2*r ≤ n ∧ n ≤ 2*r+1 := by dsimp [r]; omega
  have hq : 4*r+18 < q := grows r hr
  have q2 : q*q = 2^(2*r) := by dsimp [q]; rw [←pow_add]; congr 1; omega
  have lo : q*q ≤ 2^n := q2 ▸ Nat.pow_le_pow_right (by decide) nn.1
  have hi : 2^n ≤ 2*(q*q) := by rw [q2,Nat.mul_comm 2,←pow_succ]; exact Nat.pow_le_pow_right (by decide) nn.2
  have hs : s ≤ 2*q := by
    have v := Nat.sqrt_le' (2^n); change s^2 ≤ 2^n at v
    by_contra! bad; nlinarith [Nat.mul_self_le_mul_self bad.le]
  let w := n+s+2
  have hw : w ≤ 2^(r+2) := by dsimp [w]; rw [pow_add]; change n+s+2 ≤ q*4; omega
  have hg : 16*w^2 ≤ 2^(2*r+8) := by
    calc 16*w^2 ≤ 16*(2^(r+2))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
         _ = 2^(2*r+8) := by rw [show 16=(2:ℕ)^4 by decide,←pow_mul,←pow_add]; congr 1; omega
  have hb : (2*r+8)*s + (r+2) + 1 < q*q := by
    have v := Nat.mul_le_mul_left (2*r+8) hs
    have t := Nat.mul_le_mul_right q (show 4*r+18 ≤ q from hq.le)
    nlinarith
  change 2*((16*w^2)^s*w) < 2^(2^n)
  calc 2*((16*w^2)^s*w) ≤ 2*((2^(2*r+8))^s*2^(r+2)) :=
         Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hg _) hw)
       _ = 2^((2*r+8)*s+(r+2)+1) := by rw [←pow_mul,←pow_add,pow_succ]; omega
       _ < 2^(2^n) := Nat.pow_lt_pow_right (by decide) (lt_of_lt_of_le hb lo)

theorem solution (n : ℕ) (hn : 16 ≤ n) :
    let s := (2^n).sqrt
    let W := Fin (n+s+2)
    let C := (Fin s → (Bool → Bool → Bool) × W × W) × W
    let X := Fin n → Bool
    ∀ eval : C → X → Bool, ∀ x : X, ∀ b : Bool,
      ∃ f : X → Bool, f x = b ∧ ∀ c : C, eval c ≠ f := by
  let s := (2^n).sqrt
  let W := Fin (n+s+2)
  let C := (Fin s → (Bool → Bool → Bool) × W × W) × W
  let X := Fin n → Bool
  change ∀ eval : C → X → Bool, ∀ x : X, ∀ b : Bool, ∃ f : X → Bool, f x = b ∧ ∀ c : C, eval c ≠ f
  intro eval x b
  let E : C × Bool → X → Bool := fun z y => (eval z.1 y) ^^ z.2
  have less : Fintype.card (C × Bool) < Fintype.card (X → Bool) := by
    simpa [C, W, X, s, Fintype.card_prod, pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using countCodes n hn
  have notOnto : ¬Function.Surjective E := fun h => (not_le_of_gt less) (Fintype.card_le_of_surjective E h)
  obtain ⟨f, miss⟩ : ∃ f, ∀ z, E z ≠ f := by simpa [Function.Surjective] using notOnto
  by_cases h : f x = b
  · refine ⟨f,h,fun c eq => miss (c,false) ?_⟩
    funext y; simp [E,congrFun eq y]
  · refine ⟨fun y => !(f y), ?_,fun c eq => miss (c,true) ?_⟩
    · cases e : f x <;> cases b <;> simp_all
    · funext y; simp [E,congrFun eq y]
