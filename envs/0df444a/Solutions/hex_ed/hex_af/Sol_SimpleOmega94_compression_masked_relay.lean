-- Prove2me | solution 1 for SimpleOmega94.compression_masked_relay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T17:33:44.312835+00:00
-- url     : https://prove2.me/submissions/8b3c80be-65c2-4586-b1b3-08137104140a

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.CompressionMaskedRelay

/-! ## Section 0: Shared Helpers (Relay Tables, Contiguous Slices, DFS Binary Tree, Greedy Packing) -/

private def xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

private lemma xorVec_invol {n : ℕ} (x s : Fin n → Bool) : xorVec (xorVec x s) s = x := by
  funext i; simp [xorVec]

private lemma xorVec_zero {n : ℕ} (x : Fin n → Bool) : xorVec x (fun _ => false) = x := by
  funext i; simp [xorVec]

private def relayIdTab (K : Type) [Field K] (w : ℕ) : (Fin (2 * w) → Bool) → K := fun y =>
  if ∀ j : Fin w,
      y ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left w Nat.zero_lt_two)⟩ =
      y ⟨w + j.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.2 w) (Nat.two_mul w).symm⟩
  then 1 else 0

private def perm3 : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl (Fin 3),
    Equiv.swap (1 : Fin 3) 2,
    Equiv.swap (0 : Fin 3) 1,
    (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2),
    (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2),
    Equiv.swap (0 : Fin 3) 2]

private def relaySplitTab (K : Type) [Field K] (ord : Fin 6) (wL wR : ℕ) :
    (Fin (2 * (wL + wR)) → Bool) → K := fun y =>
  let bW : Fin 3 → ℕ := ![wL + wR, wL, wR]
  let off (k : Fin 3) : ℕ :=
    ∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 ord k').1 < (perm3 ord k).1), bW k'
  if (∀ j : Fin wL,
        ∃ (h0 : off 0 + j.1 < 2 * (wL + wR)) (h1 : off 1 + j.1 < 2 * (wL + wR)),
          y ⟨off 0 + j.1, h0⟩ = y ⟨off 1 + j.1, h1⟩) ∧
     (∀ j : Fin wR,
        ∃ (h0 : off 0 + wL + j.1 < 2 * (wL + wR)) (h2 : off 2 + j.1 < 2 * (wL + wR)),
          y ⟨off 0 + wL + j.1, h0⟩ = y ⟨off 2 + j.1, h2⟩)
  then 1 else 0

private lemma relaySplitTab_zero_eq (K : Type) [Field K] (wL wR : ℕ)
    (y : Fin (2 * (wL + wR)) → Bool) :
    relaySplitTab K 0 wL wR y =
      if (∀ j : Fin wL,
            y ⟨j.1, by omega⟩ = y ⟨wL + wR + j.1, by omega⟩) ∧
         (∀ j : Fin wR,
            y ⟨wL + j.1, by omega⟩ = y ⟨2 * wL + wR + j.1, by omega⟩)
      then 1 else 0 := by
  dsimp only [relaySplitTab]
  have h0 : (∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 0).1),
      (![wL + wR, wL, wR] : Fin 3 → ℕ) k') = 0 := by
    have hf : Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 0).1) = ∅ := by
      decide
    rw [hf, Finset.sum_empty]
  have h1 : (∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 1).1),
      (![wL + wR, wL, wR] : Fin 3 → ℕ) k') = wL + wR := by
    have hf : Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 1).1) = {0} := by
      decide
    rw [hf, Finset.sum_singleton]; rfl
  have h2 : (∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 2).1),
      (![wL + wR, wL, wR] : Fin 3 → ℕ) k') = 2 * wL + wR := by
    have hf : Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 2).1) = {0, 1} := by
      decide
    rw [hf, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    change (wL + wR) + wL = 2 * wL + wR; omega
  congr 1; apply propext
  simp only [h0, h1, h2, zero_add]
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨fun j => by obtain ⟨_, _, heq⟩ := hL j; exact heq,
           fun j => by obtain ⟨_, _, heq⟩ := hR j; exact heq⟩
  · rintro ⟨hL, hR⟩
    exact ⟨fun j => ⟨by omega, by omega, hL j⟩,
           fun j => ⟨by omega, by omega, hR j⟩⟩

/-! ### Contiguous Mod-Slice Arithmetic -/

private def sliceCount (off w S : ℕ) (s : Fin S) : ℕ :=
  (Finset.univ.filter fun t : Fin w => (off + t.1) % S = s.1).card

private lemma sum_sliceCount (off w S : ℕ) (hS : 1 ≤ S) :
    (∑ s : Fin S, sliceCount off w S s) = w := by
  dsimp only [sliceCount]
  rw [← Finset.card_biUnion]
  · convert Finset.card_fin w
    ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    exact ⟨⟨(off + t.1) % S, Nat.mod_lt _ (by omega)⟩, rfl⟩
  · intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    exact hne (Fin.ext (ht1.symm.trans ht2))

private lemma sliceCount_add (off w₁ w₂ S : ℕ) (s : Fin S) :
    sliceCount off (w₁ + w₂) S s =
      sliceCount off w₁ S s + sliceCount (off + w₁) w₂ S s := by
  dsimp only [sliceCount]
  let e : Fin (w₁ + w₂) ≃ Fin w₁ ⊕ Fin w₂ := finSumFinEquiv.symm
  let P : Fin (w₁ + w₂) → Prop := fun t => (off + t.1) % S = s.1
  have h1 : (Finset.univ.filter fun t : Fin (w₁ + w₂) => P t).card =
      Fintype.card { t : Fin (w₁ + w₂) // P t } := (Fintype.card_subtype P).symm
  have h2 : (Finset.univ.filter fun t : Fin w₁ => (off + t.1) % S = s.1).card =
      Fintype.card { t : Fin w₁ // (off + t.1) % S = s.1 } := (Fintype.card_subtype _).symm
  have h3 : (Finset.univ.filter fun t : Fin w₂ => (off + w₁ + t.1) % S = s.1).card =
      Fintype.card { t : Fin w₂ // (off + w₁ + t.1) % S = s.1 } := (Fintype.card_subtype _).symm
  rw [h1, h2, h3, ← Fintype.card_sum]
  apply Fintype.card_congr
  refine
    { toFun := fun ⟨t, ht⟩ =>
        if hlt : t.1 < w₁ then Sum.inl ⟨⟨t.1, hlt⟩, ht⟩
        else Sum.inr ⟨⟨t.1 - w₁, by omega⟩, by
          dsimp only [P] at ht
          have : off + w₁ + (t.1 - w₁) = off + t.1 := by omega
          rw [this]; exact ht⟩
      invFun := fun x => match x with
        | Sum.inl ⟨t, ht⟩ => ⟨⟨t.1, by omega⟩, ht⟩
        | Sum.inr ⟨t, ht⟩ => ⟨⟨w₁ + t.1, by omega⟩, by
            dsimp only [P]; rw [← Nat.add_assoc]; exact ht⟩
      left_inv := fun ⟨t, ht⟩ => by
        dsimp only
        by_cases hlt : t.1 < w₁
        · rw [dif_pos hlt]
        · rw [dif_neg hlt]; apply Subtype.ext; ext; dsimp only; omega
      right_inv := fun x => by
        rcases x with ⟨t, ht⟩ | ⟨t, ht⟩
        · dsimp only; rw [dif_pos t.2]
        · dsimp only; rw [dif_neg (by omega)]; congr 1; apply Subtype.ext; ext; dsimp only; omega }

private def sliceShift (off₁ off₂ S : ℕ) (hS : 1 ≤ S) (s : Fin S) : Fin S :=
  ⟨(s.1 + off₂ + (S - off₁ % S)) % S, Nat.mod_lt _ (by omega)⟩

private lemma sliceShift_mem_iff (off₁ off₂ t S : ℕ) (hS : 1 ≤ S) (s : Fin S) :
    (off₂ + t) % S = (sliceShift off₁ off₂ S hS s).1 ↔ (off₁ + t) % S = s.1 := by
  dsimp only [sliceShift]
  have hm1 : off₁ % S < S := Nat.mod_lt off₁ (by omega)
  have hm2 : off₂ % S < S := Nat.mod_lt off₂ (by omega)
  have hdiv1 : off₁ = S * (off₁ / S) + off₁ % S := (Nat.div_add_mod off₁ S).symm
  have hdiv2 : off₂ = S * (off₂ / S) + off₂ % S := (Nat.div_add_mod off₂ S).symm
  constructor
  · intro h
    have h1 : (off₂ + t + (S - off₂ % S) + off₁) % S =
        (s.1 + off₂ + (S - off₁ % S) + (S - off₂ % S) + off₁) % S := by
      have hL : (off₂ + t + (S - off₂ % S) + off₁) % S =
          (((off₂ + t) % S + (S - off₂ % S)) % S + off₁) % S := by
        simp only [Nat.add_mod, Nat.mod_mod]
      have hR : (s.1 + off₂ + (S - off₁ % S) + (S - off₂ % S) + off₁) % S =
          (((s.1 + off₂ + (S - off₁ % S)) % S + (S - off₂ % S)) % S + off₁) % S := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [hL, hR, h]
    have hL : off₂ + t + (S - off₂ % S) + off₁ = (off₁ + t) + S * (off₂ / S + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hR : s.1 + off₂ + (S - off₁ % S) + (S - off₂ % S) + off₁ =
        s.1 + S * (off₁ / S + off₂ / S + 2) := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    rw [hL, hR, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2] at h1
    exact h1
  · intro h
    have h1 : (s.1 + off₂ + (S - off₁ % S)) % S =
        (off₁ + t + off₂ + (S - off₁ % S)) % S := by
      have hL : (s.1 + off₂ + (S - off₁ % S)) % S =
          (((off₁ + t) % S + off₂) % S + (S - off₁ % S)) % S := by
        rw [h]; simp only [Nat.add_mod, Nat.mod_mod]
      have hR : (off₁ + t + off₂ + (S - off₁ % S)) % S =
          (((off₁ + t) % S + off₂) % S + (S - off₁ % S)) % S := by
        simp only [Nat.add_mod, Nat.mod_mod]
      exact hL.trans hR.symm
    have h3 : off₁ + t + off₂ + (S - off₁ % S) = (off₂ + t) + S * (off₁ / S + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h1, h3, Nat.add_mul_mod_self_left]

private lemma sliceCount_shift_mod (off₁ off₂ w S : ℕ) (hS : 1 ≤ S) (s : Fin S) :
    sliceCount off₂ w S ⟨(s.1 + off₂ + (S - off₁ % S)) % S, Nat.mod_lt _ (by omega)⟩ =
      sliceCount off₁ w S s := by
  dsimp only [sliceCount]
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact sliceShift_mem_iff off₁ off₂ t.1 S hS s

private lemma sliceCount_eq_zero_shift (off w S : ℕ) (hS : 1 ≤ S) (s : Fin S) :
    sliceCount off w S s =
      sliceCount 0 w S ⟨(s.1 + (S - off % S)) % S, Nat.mod_lt _ (by omega)⟩ := by
  have h := sliceCount_shift_mod off 0 w S hS s
  simpa only [add_zero] using h.symm

private lemma sliceCount_bounds (off w S : ℕ) (hS : 1 ≤ S) (s : Fin S) :
    w / S ≤ sliceCount off w S s ∧ sliceCount off w S s ≤ w / S + 1 := by
  rw [sliceCount_eq_zero_shift off w S hS s]
  let s' : Fin S := ⟨(s.1 + (S - off % S)) % S, Nat.mod_lt _ (by omega)⟩
  dsimp only [sliceCount]
  let q := w / S
  let r := w % S
  have hwr : w = q * S + r := (Nat.div_add_mod w S).symm.trans (by rw [Nat.mul_comm])
  have hrlt : r < S := Nat.mod_lt w (by omega)
  have hcard : (Finset.univ.filter fun t : Fin w => (0 + t.1) % S = s'.1).card =
      q + if s'.1 < r then 1 else 0 := by
    have hbi : (Finset.univ.filter fun t : Fin w => (0 + t.1) % S = s'.1) =
        (Finset.range (q + if s'.1 < r then 1 else 0)).attach.image (fun j =>
          ⟨j.1 * S + s'.1, by
            have hj := Finset.mem_range.mp j.2
            split_ifs at hj with hsr
            · have : j.1 ≤ q := by omega
              rcases lt_or_eq_of_le this with hlt | heq
              · nlinarith [s'.2]
              · rw [heq]; omega
            · have : j.1 + 1 ≤ q := by omega
              nlinarith [s'.2]⟩) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_add, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hmod
        refine ⟨t.1 / S, ?_, by ext; dsimp only; rw [← hmod, Nat.mul_comm, Nat.div_add_mod]⟩
        have ht := t.2
        have hdm : t.1 = S * (t.1 / S) + s'.1 := by rw [← hmod]; exact (Nat.div_add_mod t.1 S).symm
        split_ifs with hsr
        · by_contra hge; push Not at hge; nlinarith [s'.2]
        · by_contra hge; push Not at hge; nlinarith [s'.2]
      · rintro ⟨j, _, hteq⟩
        have hval := congrArg Fin.val hteq
        dsimp only at hval; rw [← hval, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s'.2]
    rw [hbi, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b hab
      apply Subtype.ext
      have hval := congrArg Fin.val hab
      dsimp only at hval
      have : a.1 * S = b.1 * S := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < S) this
  rw [hcard]; split_ifs <;> omega

private lemma sum_sliceCount_sq (off w S : ℕ) (hS : 1 ≤ S) :
    (∑ s : Fin S, (2 * sliceCount off w S s) ^ 2) ≤ (4 * w ^ 2) / S + 4 * w := by
  have hsum := sum_sliceCount off w S hS
  have hbd : ∀ s : Fin S, sliceCount off w S s ≤ w / S + 1 := fun s => (sliceCount_bounds off w S hS s).2
  have hstep : ∑ s : Fin S, (2 * sliceCount off w S s) ^ 2 ≤
      4 * (w / S + 1) * ∑ s : Fin S, sliceCount off w S s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 := hbd s
    have : (2 * sliceCount off w S s) ^ 2 = 4 * sliceCount off w S s * sliceCount off w S s := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h1)
  rw [hsum] at hstep
  have hdiv : 4 * (w / S) * w ≤ (4 * w ^ 2) / S := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < S)]
    have hq : (w / S) * S ≤ w := Nat.div_mul_le_self w S
    calc 4 * (w / S) * w * S = 4 * ((w / S) * S) * w := by ring
      _ ≤ 4 * w * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 4 hq)
      _ = 4 * w ^ 2 := by ring
  calc ∑ s : Fin S, (2 * sliceCount off w S s) ^ 2
      ≤ 4 * (w / S + 1) * w := hstep
    _ = 4 * (w / S) * w + 4 * w := by ring
    _ ≤ (4 * w ^ 2) / S + 4 * w := Nat.add_le_add_right hdiv _

private lemma sum_div_le_div_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ) (hd : 1 ≤ d) :
    (∑ i ∈ s, f i / d) ≤ (∑ i ∈ s, f i) / d := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < d), Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self (f i) d

private noncomputable def sliceEquiv (off w S : ℕ) (s : Fin S) :
    Fin (sliceCount off w S s) ≃ { t : Fin w // (off + t.1) % S = s.1 } :=
  let fs := Finset.univ.filter fun t : Fin w => (off + t.1) % S = s.1
  ((fs.orderIsoOfFin rfl).toEquiv).trans
    { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### 1-Based Full Binary Tree & DFS Leaf Order -/

private def dfsLeaves (d : ℕ) (hd : 1 ≤ d) : (k : ℕ) → 1 ≤ k → k < 2 * d → List (Fin d) :=
  fun k hk1 hk2 =>
    if h : k < d then
      dfsLeaves d hd (2 * k) (by omega) (by omega) ++
      dfsLeaves d hd (2 * k + 1) (by omega) (by omega)
    else [⟨k - d, by omega⟩]
termination_by k => 2 * d - k

private lemma mem_dfsLeaves_iff (d : ℕ) (hd : 1 ≤ d) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 * d) (p : Fin d),
      p ∈ dfsLeaves d hd k hk1 hk2 ↔ ∃ t : ℕ, (d + p.1) / 2 ^ t = k := by
  intro k hk1 hk2 p
  unfold dfsLeaves
  split_ifs with h
  · rw [List.mem_append, mem_dfsLeaves_iff d hd (2 * k) (by omega) (by omega) p,
      mem_dfsLeaves_iff d hd (2 * k + 1) (by omega) (by omega) p]
    constructor
    · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · refine ⟨t + 1, ?_⟩; rw [pow_succ, ← Nat.div_div_eq_div_mul, ht]; omega
      · refine ⟨t + 1, ?_⟩; rw [pow_succ, ← Nat.div_div_eq_div_mul, ht]; omega
    · rintro ⟨t, ht⟩
      cases t with
      | zero => simp at ht; omega
      | succ t' =>
        rw [pow_succ, ← Nat.div_div_eq_div_mul] at ht
        let q := (d + p.1) / 2 ^ t'
        have hq : q / 2 = k := ht
        by_cases hpar : q % 2 = 0
        · left; exact ⟨t', by omega⟩
        · right; exact ⟨t', by omega⟩
  · simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, by simp; omega⟩
    · rintro ⟨t, ht⟩
      cases t with
      | zero => simp at ht; ext; dsimp only; omega
      | succ t' =>
        exfalso
        have h1 : (d + p.1) / 2 ^ (t' + 1) ≤ (d + p.1) / 2 :=
          Nat.div_le_div_left (by have := Nat.one_le_two_pow (n := t'); rw [pow_succ]; omega) (by omega)
        have h2 : (d + p.1) / 2 < d := by omega
        omega
termination_by k => 2 * d - k

private lemma dfsLeaves_nodup (d : ℕ) (hd : 1 ≤ d) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 * d), (dfsLeaves d hd k hk1 hk2).Nodup := by
  intro k hk1 hk2
  unfold dfsLeaves
  split_ifs with h
  · rw [List.nodup_append]
    refine ⟨dfsLeaves_nodup d hd (2 * k) (by omega) (by omega),
            dfsLeaves_nodup d hd (2 * k + 1) (by omega) (by omega), ?_⟩
    intro p hp1 q hp2 hpq; subst hpq
    rw [mem_dfsLeaves_iff] at hp1 hp2
    rcases hp1 with ⟨t₁, ht₁⟩; rcases hp2 with ⟨t₂, ht₂⟩
    have hne : ∀ a b : ℕ, a < b → (d + p.1) / 2 ^ b ≤ (d + p.1) / 2 ^ a / 2 := by
      intro a b hab
      have hpow : 2 ^ a * 2 ≤ 2 ^ b := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) hab
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_left hpow (by positivity)
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have := hne t₁ t₂ hlt; rw [ht₁, ht₂] at this; omega
    · omega
    · have := hne t₂ t₁ hgt; rw [ht₁, ht₂] at this; omega
  · exact List.nodup_singleton _

private lemma dfsLeaves_root_mem (d : ℕ) (hd : 1 ≤ d) (p : Fin d) :
    p ∈ dfsLeaves d hd 1 (by omega) (by omega) := by
  rw [mem_dfsLeaves_iff]
  refine ⟨Nat.log 2 (d + p.1), ?_⟩
  have hpos : 0 < d + p.1 := by omega
  have h1 : 2 ^ Nat.log 2 (d + p.1) ≤ d + p.1 := Nat.pow_log_le_self 2 (by omega)
  have h2 : d + p.1 < 2 ^ (Nat.log 2 (d + p.1) + 1) := Nat.lt_pow_succ_log_self (by omega) _
  rw [pow_succ] at h2
  have hq1 : 1 ≤ (d + p.1) / 2 ^ Nat.log 2 (d + p.1) := Nat.div_pos h1 (Nat.two_pow_pos _)
  have hq2 : (d + p.1) / 2 ^ Nat.log 2 (d + p.1) < 2 := Nat.div_lt_of_lt_mul (by linarith)
  omega

private def subWNode (d : ℕ) (hd : 1 ≤ d) (wLeaf : Fin d → ℕ)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 * d) : ℕ :=
  ((dfsLeaves d hd k hk1 hk2).map wLeaf).sum

private lemma subWNode_split (d : ℕ) (hd : 1 ≤ d) (wLeaf : Fin d → ℕ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d) :
    subWNode d hd wLeaf k hk1 (by omega) =
      subWNode d hd wLeaf (2 * k) (by omega) (by omega) +
      subWNode d hd wLeaf (2 * k + 1) (by omega) (by omega) := by
  dsimp only [subWNode]
  conv_lhs => unfold dfsLeaves
  rw [dif_pos hkd, List.map_append, List.sum_append]

private lemma subWNode_leaf (d : ℕ) (hd : 1 ≤ d) (wLeaf : Fin d → ℕ) (p : Fin d) :
    subWNode d hd wLeaf (d + p.1) (by omega) (by omega) = wLeaf p := by
  dsimp only [subWNode]
  conv_lhs => unfold dfsLeaves
  rw [dif_neg (by omega)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  congr 1; ext; dsimp only; omega

private lemma subWNode_root (d : ℕ) (hd : 1 ≤ d) (wLeaf : Fin d → ℕ) :
    subWNode d hd wLeaf 1 (by omega) (by omega) = ∑ p : Fin d, wLeaf p := by
  dsimp only [subWNode]
  have hto : (dfsLeaves d hd 1 (by omega) (by omega)).toFinset = Finset.univ := by
    ext p; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact dfsLeaves_root_mem d hd p
  rw [← hto, List.sum_toFinset wLeaf (dfsLeaves_nodup d hd 1 (by omega) (by omega))]

private lemma subWNode_eq_filter_sum (d : ℕ) (hd : 1 ≤ d) (wLeaf : Fin d → ℕ)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 * d) :
    subWNode d hd wLeaf k hk1 hk2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d => ∃ t : ℕ, (d + p.1) / 2 ^ t = k), wLeaf p := by
  dsimp only [subWNode]
  have hto : (dfsLeaves d hd k hk1 hk2).toFinset =
      Finset.univ.filter (fun p : Fin d => ∃ t : ℕ, (d + p.1) / 2 ^ t = k) := by
    ext p; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_dfsLeaves_iff d hd k hk1 hk2 p
  rw [← hto, List.sum_toFinset wLeaf (dfsLeaves_nodup d hd k hk1 hk2)]

private lemma subWNode_le_root (d : ℕ) (hd : 1 ≤ d) (wLeaf : Fin d → ℕ)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 * d) :
    subWNode d hd wLeaf k hk1 hk2 ≤ ∑ p : Fin d, wLeaf p := by
  rw [subWNode_eq_filter_sum]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private lemma sum_subWNode_le (d D_rel : ℕ) (hd : 1 ≤ d) (hdD : d ≤ D_rel) (wLeaf : Fin d → ℕ) :
    (∑ i : Fin (2 * d - 1), subWNode d hd wLeaf (i.1 + 1) (by omega) (by omega)) ≤
      (1 + Nat.clog 2 D_rel) * ∑ p : Fin d, wLeaf p := by
  have hrewrite : ∀ i : Fin (2 * d - 1),
      subWNode d hd wLeaf (i.1 + 1) (by omega) (by omega) =
        ∑ p : Fin d, if ∃ t : ℕ, (d + p.1) / 2 ^ t = i.1 + 1 then wLeaf p else 0 := fun i => by
    rw [subWNode_eq_filter_sum, Finset.sum_filter]
  simp_rw [hrewrite]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right (wLeaf p) ?_
  have hsub : (Finset.univ.filter fun i : Fin (2 * d - 1) =>
        ∃ t : ℕ, (d + p.1) / 2 ^ t = i.1 + 1).card ≤ 1 + Nat.log 2 (d + p.1) := by
    let f : ℕ → Option (Fin (2 * d - 1)) := fun t =>
      let q := (d + p.1) / 2 ^ t
      if h : 1 ≤ q ∧ q < 2 * d then some ⟨q - 1, by omega⟩ else none
    have hmem : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * d - 1) =>
          ∃ t : ℕ, (d + p.1) / 2 ^ t = i.1 + 1),
        some i ∈ (Finset.range (1 + Nat.log 2 (d + p.1))).image f := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨t, ht⟩
      have htle : t ≤ Nat.log 2 (d + p.1) := by
        by_contra hgt; push Not at hgt
        have hlt : d + p.1 < 2 ^ t :=
          lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) (d + p.1))
            (Nat.pow_le_pow_right (by omega) hgt)
        rw [Nat.div_eq_of_lt hlt] at ht; omega
      refine Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [f]; rw [dif_pos (by omega)]; congr 1; ext; dsimp only; omega
    have hinj : ∀ a b : Fin (2 * d - 1), some a = some b → a = b := fun _ _ h => Option.some.inj h
    calc (Finset.univ.filter fun i : Fin (2 * d - 1) =>
            ∃ t : ℕ, (d + p.1) / 2 ^ t = i.1 + 1).card
        = ((Finset.univ.filter fun i : Fin (2 * d - 1) =>
            ∃ t : ℕ, (d + p.1) / 2 ^ t = i.1 + 1).image some).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((Finset.range (1 + Nat.log 2 (d + p.1))).image f).card :=
          Finset.card_le_card (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hmem i hi)
      _ ≤ (Finset.range (1 + Nat.log 2 (d + p.1))).card := Finset.card_image_le
      _ = 1 + Nat.log 2 (d + p.1) := Finset.card_range _
  have hlog : Nat.log 2 (d + p.1) ≤ Nat.clog 2 D_rel := by
    have hlt : d + p.1 < 2 ^ (Nat.clog 2 D_rel + 1) := by
      have h1 : D_rel ≤ 2 ^ Nat.clog 2 D_rel := Nat.le_pow_clog (by omega) D_rel
      rw [pow_succ]; omega
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)
  omega

private lemma sum_subWNode_sq_le (d D_rel : ℕ) (hd : 1 ≤ d) (hdD : d ≤ D_rel) (wLeaf : Fin d → ℕ) :
    (∑ i : Fin (2 * d - 1), (subWNode d hd wLeaf (i.1 + 1) (by omega) (by omega)) ^ 2) ≤
      (1 + Nat.clog 2 D_rel) * (∑ p : Fin d, wLeaf p) ^ 2 := by
  calc (∑ i : Fin (2 * d - 1), (subWNode d hd wLeaf (i.1 + 1) (by omega) (by omega)) ^ 2)
      ≤ ∑ i : Fin (2 * d - 1),
          (∑ p : Fin d, wLeaf p) * subWNode d hd wLeaf (i.1 + 1) (by omega) (by omega) :=
        Finset.sum_le_sum fun i _ => by
          rw [sq]; exact Nat.mul_le_mul_right _ (subWNode_le_root d hd wLeaf _ _ _)
    _ = (∑ p : Fin d, wLeaf p) *
          ∑ i : Fin (2 * d - 1), subWNode d hd wLeaf (i.1 + 1) (by omega) (by omega) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (∑ p : Fin d, wLeaf p) * ((1 + Nat.clog 2 D_rel) * ∑ p : Fin d, wLeaf p) :=
        Nat.mul_le_mul_left _ (sum_subWNode_le d D_rel hd hdD wLeaf)
    _ = (1 + Nat.clog 2 D_rel) * (∑ p : Fin d, wLeaf p) ^ 2 := by ring

private def offNode (d : ℕ) (hd : 1 ≤ d) (wLeaf : Fin d → ℕ) :
    (k : ℕ) → 1 ≤ k → k < 2 * d → ℕ
  | k, hk1, hk2 =>
      if h1 : k = 1 then 0
      else
        let p := k / 2
        have hp1 : 1 ≤ p := by omega
        if k % 2 = 0 then offNode d hd wLeaf p hp1 (by omega)
        else offNode d hd wLeaf p hp1 (by omega) +
             subWNode d hd wLeaf (2 * p) (by omega) (by omega)
termination_by k => k

private lemma offNode_left (d : ℕ) (hd : 1 ≤ d) (wLeaf : Fin d → ℕ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d) :
    offNode d hd wLeaf (2 * k) (by omega) (by omega) = offNode d hd wLeaf k hk1 (by omega) := by
  conv_lhs => unfold offNode
  rw [dif_neg (by omega), if_pos (by omega)]
  have hdiv : 2 * k / 2 = k := by omega
  simp_rw [hdiv]

private lemma offNode_right (d : ℕ) (hd : 1 ≤ d) (wLeaf : Fin d → ℕ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d) :
    offNode d hd wLeaf (2 * k + 1) (by omega) (by omega) =
      offNode d hd wLeaf k hk1 (by omega) + subWNode d hd wLeaf (2 * k) (by omega) (by omega) := by
  conv_lhs => unfold offNode
  rw [dif_neg (by omega), if_neg (by omega)]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp_rw [hdiv]

private lemma sliceCount_subWNode_split (d : ℕ) (hd : 1 ≤ d) (wLeaf : Fin d → ℕ)
    (S : ℕ) (s : Fin S) (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d) :
    sliceCount (offNode d hd wLeaf k hk1 (by omega))
        (subWNode d hd wLeaf k hk1 (by omega)) S s =
      sliceCount (offNode d hd wLeaf (2 * k) (by omega) (by omega))
        (subWNode d hd wLeaf (2 * k) (by omega) (by omega)) S s +
      sliceCount (offNode d hd wLeaf (2 * k + 1) (by omega) (by omega))
        (subWNode d hd wLeaf (2 * k + 1) (by omega) (by omega)) S s := by
  rw [subWNode_split d hd wLeaf k hk1 hkd, offNode_left d hd wLeaf k hk1 hkd,
      offNode_right d hd wLeaf k hk1 hkd]
  exact sliceCount_add _ _ _ S s

private lemma sliceShift_invol (off₁ off₂ S : ℕ) (hS : 1 ≤ S) (s : Fin S) :
    sliceShift off₂ off₁ S hS (sliceShift off₁ off₂ S hS s) = s := by
  apply Fin.ext; dsimp only [sliceShift]
  have hm1 : off₁ % S < S := Nat.mod_lt off₁ (by omega)
  have hm2 : off₂ % S < S := Nat.mod_lt off₂ (by omega)
  have hdiv1 : off₁ = S * (off₁ / S) + off₁ % S := (Nat.div_add_mod off₁ S).symm
  have hdiv2 : off₂ = S * (off₂ / S) + off₂ % S := (Nat.div_add_mod off₂ S).symm
  have hnorm : ((s.1 + off₂ + (S - off₁ % S)) % S + off₁ + (S - off₂ % S)) % S =
      (s.1 + off₂ + (S - off₁ % S) + off₁ + (S - off₂ % S)) % S := by
    simp only [Nat.add_mod, Nat.mod_mod]
  rw [hnorm]
  have h3 : s.1 + off₂ + (S - off₁ % S) + off₁ + (S - off₂ % S) =
      s.1 + S * (off₁ / S + off₂ / S + 2) := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]

private lemma sliceEquiv_shift_val (off₁ off₂ w S : ℕ) (hS : 1 ≤ S) (s : Fin S)
    (b : Fin (sliceCount off₁ w S s)) :
    (sliceEquiv off₂ w S (sliceShift off₁ off₂ S hS s)
      (b.cast (sliceCount_shift_mod off₁ off₂ w S hS s).symm)).1 =
    (sliceEquiv off₁ w S s b).1 := by
  dsimp only [sliceEquiv, Equiv.trans_apply, OrderIso.toEquiv_symm, RelIso.coe_fn_toEquiv]
  have hset : (Finset.univ.filter fun t : Fin w => (off₂ + t.1) % S = (sliceShift off₁ off₂ S hS s).1) =
      (Finset.univ.filter fun t : Fin w => (off₁ + t.1) % S = s.1) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact sliceShift_mem_iff off₁ off₂ t.1 S hS s
  have hgen : ∀ (A B : Finset (Fin w)) (hAB : A = B) (m₁ m₂ : ℕ)
      (hm1 : A.card = m₁) (hm2 : B.card = m₂) (hm : m₂ = m₁) (idx : Fin m₂),
      ((A.orderIsoOfFin hm1) (idx.cast hm)).1 = ((B.orderIsoOfFin hm2) idx).1 := by
    intro A B hAB m₁ m₂ hm1 hm2 hm idx; subst hAB; subst hm; rfl
  exact hgen _ _ hset _ _ rfl rfl (sliceCount_shift_mod off₁ off₂ w S hS s).symm b

private lemma finVal_eq_of_heq {a b : ℕ} (hab : a = b) {x : Fin a} {y : Fin b} (h : HEq x y) :
    x.1 = y.1 := by
  subst hab; exact congrArg Fin.val (eq_of_heq h)

private lemma strictMono_equiv_fin_eq_id {n : ℕ} (e : Fin n ≃ Fin n) (hm : StrictMono e) :
    ∀ i : Fin n, e i = i := by
  have hle : ∀ (f : Fin n → Fin n), StrictMono f → ∀ i : Fin n, i.1 ≤ (f i).1 := by
    intro f hf i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 : k ≤ (f ⟨k, by omega⟩).1 := ih (by omega)
      have h2 : (f ⟨k, by omega⟩).1 < (f ⟨k + 1, hk⟩).1 := hf (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by
        simp [Fin.lt_def])
      dsimp only; omega
  have hms : StrictMono e.symm := by
    intro a b hab
    by_contra hnot
    have hba : e.symm b ≤ e.symm a := not_lt.mp hnot
    have h1 := hm.monotone hba
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    exact not_le.mpr hab h1
  intro i
  have h1 := hle e hm i
  have h2 := hle e.symm hms (e i)
  rw [e.symm_apply_apply] at h2
  exact Fin.ext (by omega)

private lemma sliceEquiv_strictMono (off w S : ℕ) (s : Fin S) :
    StrictMono (fun j : Fin (sliceCount off w S s) => (sliceEquiv off w S s j).1) := by
  intro a b hab
  dsimp only [sliceEquiv, Equiv.trans_apply, RelIso.coe_fn_toEquiv]
  exact ((Finset.univ.filter fun t : Fin w => (off + t.1) % S = s.1).orderIsoOfFin rfl).strictMono hab

private lemma sliceEquiv_add (off w₁ w₂ S : ℕ) (s : Fin S)
    (j : Fin (sliceCount off (w₁ + w₂) S s)) :
    if hj : j.1 < sliceCount off w₁ S s then
      (sliceEquiv off (w₁ + w₂) S s j).1.1 = (sliceEquiv off w₁ S s ⟨j.1, hj⟩).1.1
    else
      (sliceEquiv off (w₁ + w₂) S s j).1.1 =
        w₁ + (sliceEquiv (off + w₁) w₂ S s ⟨j.1 - sliceCount off w₁ S s, by
          have := sliceCount_add off w₁ w₂ S s; have := j.2; omega⟩).1.1 := by
  have hadd := sliceCount_add off w₁ w₂ S s
  let c₁ := sliceCount off w₁ S s
  let c₂ := sliceCount (off + w₁) w₂ S s
  let f : Fin (c₁ + c₂) → { t : Fin (w₁ + w₂) // (off + t.1) % S = s.1 } := fun k =>
    if hk : k.1 < c₁ then
      let t := sliceEquiv off w₁ S s ⟨k.1, hk⟩
      ⟨⟨t.1.1, by omega⟩, t.2⟩
    else
      let t := sliceEquiv (off + w₁) w₂ S s ⟨k.1 - c₁, by omega⟩
      ⟨⟨w₁ + t.1.1, by omega⟩, by simpa only [Nat.add_assoc] using t.2⟩
  have hf_mono : StrictMono (fun k => (f k).1) := by
    intro a b hab
    dsimp only [f]
    by_cases ha : a.1 < c₁ <;> by_cases hb : b.1 < c₁
    · rw [dif_pos ha, dif_pos hb]
      exact sliceEquiv_strictMono off w₁ S s (show (⟨a.1, ha⟩ : Fin c₁) < ⟨b.1, hb⟩ from hab)
    · rw [dif_pos ha, dif_neg hb]
      have h1 := (sliceEquiv off w₁ S s ⟨a.1, ha⟩).1.2
      change (sliceEquiv off w₁ S s ⟨a.1, ha⟩).1.1 < w₁ + _
      omega
    · exfalso; exact ha (lt_trans hab hb)
    · rw [dif_neg ha, dif_neg hb]
      have hlt : (⟨a.1 - c₁, by omega⟩ : Fin c₂) < ⟨b.1 - c₁, by omega⟩ := by
        simp only [Fin.lt_def]; have : a.1 < b.1 := hab; omega
      have h1 := sliceEquiv_strictMono (off + w₁) w₂ S s hlt
      change w₁ + (sliceEquiv (off + w₁) w₂ S s ⟨a.1 - c₁, _⟩).1.1 <
        w₁ + (sliceEquiv (off + w₁) w₂ S s ⟨b.1 - c₁, _⟩).1.1
      have : (sliceEquiv (off + w₁) w₂ S s ⟨a.1 - c₁, _⟩).1.1 <
          (sliceEquiv (off + w₁) w₂ S s ⟨b.1 - c₁, _⟩).1.1 := h1
      omega
  have hf_inj : Function.Injective f := fun a b hab =>
    hf_mono.injective (congrArg Subtype.val hab)
  have hcard : Fintype.card (Fin (c₁ + c₂)) =
      Fintype.card { t : Fin (w₁ + w₂) // (off + t.1) % S = s.1 } := by
    rw [Fintype.card_fin, ← Fintype.card_congr (sliceEquiv off (w₁ + w₂) S s), Fintype.card_fin]
    exact hadd.symm
  let ef : Fin (c₁ + c₂) ≃ { t : Fin (w₁ + w₂) // (off + t.1) % S = s.1 } :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)
  let e : Fin (c₁ + c₂) ≃ Fin (c₁ + c₂) :=
    ef.trans ((sliceEquiv off (w₁ + w₂) S s).symm.trans (finCongr hadd))
  have hcast_id : ∀ z : Fin (sliceCount off (w₁ + w₂) S s),
      ((finCongr hadd) z).cast hadd.symm = z := fun _ => Fin.ext rfl
  have he_val : ∀ x : Fin (c₁ + c₂),
      sliceEquiv off (w₁ + w₂) S s ((e x).cast hadd.symm) = f x := fun x => by
    dsimp only [e, ef, Equiv.trans_apply]
    rw [hcast_id, (sliceEquiv off (w₁ + w₂) S s).apply_symm_apply]
    rfl
  have he_mono : StrictMono e := by
    intro a b hab
    by_contra hnot
    have hle : e b ≤ e a := not_lt.mp hnot
    have hle' : (sliceEquiv off (w₁ + w₂) S s ((e b).cast hadd.symm)).1 ≤
        (sliceEquiv off (w₁ + w₂) S s ((e a).cast hadd.symm)).1 :=
      (sliceEquiv_strictMono off (w₁ + w₂) S s).monotone hle
    rw [he_val a, he_val b] at hle'
    exact not_le.mpr (hf_mono hab) hle'
  have heq : f (j.cast hadd) = sliceEquiv off (w₁ + w₂) S s j := by
    have h1 := strictMono_equiv_fin_eq_id e he_mono (j.cast hadd)
    rw [← he_val (j.cast hadd), h1]
    congr 1
  have hval := congrArg (fun x => x.1.1) heq
  rw [← hval]
  dsimp only [f, Fin.val_cast]
  split_ifs <;> rfl

private lemma sliceTotalEquiv_left_inv_aux (off w S : ℕ) (s s' : Fin S)
    (j : Fin (sliceCount off w S s)) (hs : s' = s)
    (hmem : (off + (sliceEquiv off w S s j).1.1) % S = s'.1) :
    (⟨s', (sliceEquiv off w S s').symm ⟨(sliceEquiv off w S s j).1, hmem⟩⟩ :
      Σ a : Fin S, Fin (sliceCount off w S a)) = ⟨s, j⟩ := by
  subst hs
  exact Sigma.ext rfl (heq_of_eq ((sliceEquiv off w S s').symm_apply_apply j))

private noncomputable def sliceTotalEquiv (off w S : ℕ) (hS : 1 ≤ S) :
    (Σ s : Fin S, Fin (sliceCount off w S s)) ≃ Fin w where
  toFun := fun ⟨s, j⟩ => (sliceEquiv off w S s j).1
  invFun := fun t =>
    let s : Fin S := ⟨(off + t.1) % S, Nat.mod_lt _ (by omega)⟩
    ⟨s, (sliceEquiv off w S s).symm ⟨t, rfl⟩⟩
  left_inv := fun ⟨s, j⟩ =>
    sliceTotalEquiv_left_inv_aux off w S s
      ⟨(off + (sliceEquiv off w S s j).1.1) % S, Nat.mod_lt _ (by omega)⟩ j
      (Fin.ext (sliceEquiv off w S s j).2) rfl
  right_inv := fun t => by
    dsimp only
    exact congrArg Subtype.val ((sliceEquiv off w S _).apply_symm_apply ⟨t, rfl⟩)

private lemma sliceTotalEquiv_symm_eq_of_val {off w S : ℕ} (hS : 1 ≤ S) (t : Fin w)
    (x : Fin (sliceCount off w S ((sliceTotalEquiv off w S hS).symm t).1))
    (hx : x.1 = ((sliceTotalEquiv off w S hS).symm t).2.1) :
    sliceTotalEquiv off w S hS ⟨((sliceTotalEquiv off w S hS).symm t).1, x⟩ = t := by
  have hxeq : x = ((sliceTotalEquiv off w S hS).symm t).2 := Fin.ext hx
  rw [hxeq]; exact (sliceTotalEquiv off w S hS).apply_symm_apply t

private lemma sliceEquiv_symm_eq_of_val {off w S : ℕ} (hS : 1 ≤ S) (t : Fin w)
    (x : Fin (sliceCount off w S ((sliceTotalEquiv off w S hS).symm t).1))
    (hx : x.1 = ((sliceTotalEquiv off w S hS).symm t).2.1) :
    (sliceEquiv off w S ((sliceTotalEquiv off w S hS).symm t).1 x).1 = t :=
  sliceTotalEquiv_symm_eq_of_val hS t x hx

private def dfsBitPos (d : ℕ) (hd : 1 ≤ d) (w : Fin d → ℕ) :
    (k : ℕ) → (hk1 : 1 ≤ k) → (hk2 : k < 2 * d) →
      Fin (subWNode d hd w k hk1 hk2) → Σ p : Fin d, Fin (w p) :=
  fun k hk1 hk2 t =>
    if h : k < d then
      have hsp := subWNode_split d hd w k hk1 h
      if ht : t.1 < subWNode d hd w (2 * k) (by omega) (by omega) then
        dfsBitPos d hd w (2 * k) (by omega) (by omega) ⟨t.1, ht⟩
      else
        dfsBitPos d hd w (2 * k + 1) (by omega) (by omega)
          ⟨t.1 - subWNode d hd w (2 * k) (by omega) (by omega), by have := t.2; omega⟩
    else
      let p : Fin d := ⟨k - d, by omega⟩
      have hlf : subWNode d hd w k hk1 hk2 = w p := by
        have hk : k = d + p.1 := by dsimp [p]; omega
        have hgen : ∀ (k' : ℕ) (h1 : 1 ≤ k') (h2 : k' < 2 * d) (heq : k' = d + p.1),
            subWNode d hd w k' h1 h2 = w p := by
          intro k' h1 h2 heq; subst heq; exact subWNode_leaf d hd w p
        exact hgen k hk1 hk2 hk
      ⟨p, t.cast hlf⟩
termination_by k => 2 * d - k

private lemma dfsBitPos_left (d : ℕ) (hd : 1 ≤ d) (w : Fin d → ℕ)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) (t : Fin (subWNode d hd w k hk1 (by omega)))
    (ht : t.1 < subWNode d hd w (2 * k) (by omega) (by omega)) :
    dfsBitPos d hd w k hk1 (by omega) t =
      dfsBitPos d hd w (2 * k) (by omega) (by omega) ⟨t.1, ht⟩ := by
  conv_lhs => unfold dfsBitPos
  rw [dif_pos hk, dif_pos ht]

private lemma dfsBitPos_right (d : ℕ) (hd : 1 ≤ d) (w : Fin d → ℕ)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) (t : Fin (subWNode d hd w k hk1 (by omega)))
    (ht : ¬ t.1 < subWNode d hd w (2 * k) (by omega) (by omega)) :
    dfsBitPos d hd w k hk1 (by omega) t =
      dfsBitPos d hd w (2 * k + 1) (by omega) (by omega)
        ⟨t.1 - subWNode d hd w (2 * k) (by omega) (by omega), by
          have := subWNode_split d hd w k hk1 hk; have := t.2; omega⟩ := by
  conv_lhs => unfold dfsBitPos
  rw [dif_pos hk, dif_neg ht]

private lemma dfsBitPos_leaf (d : ℕ) (hd : 1 ≤ d) (w : Fin d → ℕ) (p : Fin d)
    (t : Fin (subWNode d hd w (d + p.1) (by omega) (by omega))) :
    dfsBitPos d hd w (d + p.1) (by omega) (by omega) t =
      ⟨p, t.cast (subWNode_leaf d hd w p)⟩ := by
  conv_lhs => unfold dfsBitPos
  rw [dif_neg (by omega : ¬ d + p.1 < d)]
  have hp : (⟨d + p.1 - d, by have := p.2; omega⟩ : Fin d) = p := Fin.ext (by dsimp only; omega)
  have hgen : ∀ (p₁ p₂ : Fin d) (he : p₁ = p₂)
      (h1 : subWNode d hd w (d + p.1) (by omega) (by omega) = w p₁)
      (h2 : subWNode d hd w (d + p.1) (by omega) (by omega) = w p₂),
      (⟨p₁, t.cast h1⟩ : Σ q : Fin d, Fin (w q)) = ⟨p₂, t.cast h2⟩ := by
    intro p₁ p₂ he _ _; subst he; rfl
  exact hgen _ _ hp _ _

private lemma dfsBitPos_mem (d : ℕ) (hd : 1 ≤ d) (w : Fin d → ℕ) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 * d) (t : Fin (subWNode d hd w k hk1 hk2)),
      (dfsBitPos d hd w k hk1 hk2 t).1 ∈ dfsLeaves d hd k hk1 hk2 := by
  intro k hk1 hk2 t
  unfold dfsLeaves
  split_ifs with h
  · rw [List.mem_append]
    by_cases ht : t.1 < subWNode d hd w (2 * k) (by omega) (by omega)
    · left; rw [dfsBitPos_left d hd w k hk1 h t ht]
      exact dfsBitPos_mem d hd w (2 * k) (by omega) (by omega) _
    · right; rw [dfsBitPos_right d hd w k hk1 h t ht]
      exact dfsBitPos_mem d hd w (2 * k + 1) (by omega) (by omega) _
  · rw [List.mem_singleton]
    conv_lhs => unfold dfsBitPos
    rw [dif_neg h]
termination_by k => 2 * d - k

private lemma dfsBitPos_inj (d : ℕ) (hd : 1 ≤ d) (w : Fin d → ℕ) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 * d),
      Function.Injective (dfsBitPos d hd w k hk1 hk2) := by
  intro k hk1 hk2 a b hab
  by_cases h : k < d
  · have hnd := dfsLeaves_nodup d hd k hk1 hk2
    unfold dfsLeaves at hnd; rw [dif_pos h, List.nodup_append] at hnd
    have hdisj := hnd.2.2
    by_cases ha : a.1 < subWNode d hd w (2 * k) (by omega) (by omega) <;>
    by_cases hb : b.1 < subWNode d hd w (2 * k) (by omega) (by omega)
    · rw [dfsBitPos_left d hd w k hk1 h a ha, dfsBitPos_left d hd w k hk1 h b hb] at hab
      have h1 := dfsBitPos_inj d hd w (2 * k) (by omega) (by omega) hab
      have hval : (⟨a.1, ha⟩ : Fin (subWNode d hd w (2 * k) (by omega) (by omega))).1 =
          (⟨b.1, hb⟩ : Fin (subWNode d hd w (2 * k) (by omega) (by omega))).1 :=
        congrArg Fin.val h1
      exact Fin.ext hval
    · rw [dfsBitPos_left d hd w k hk1 h a ha, dfsBitPos_right d hd w k hk1 h b hb] at hab
      exfalso
      exact hdisj _ (dfsBitPos_mem d hd w (2 * k) (by omega) (by omega) _)
        _ (dfsBitPos_mem d hd w (2 * k + 1) (by omega) (by omega) _) (congrArg Sigma.fst hab)
    · rw [dfsBitPos_right d hd w k hk1 h a ha, dfsBitPos_left d hd w k hk1 h b hb] at hab
      exfalso
      exact hdisj _ (dfsBitPos_mem d hd w (2 * k) (by omega) (by omega) _)
        _ (dfsBitPos_mem d hd w (2 * k + 1) (by omega) (by omega) _) (congrArg Sigma.fst hab).symm
    · rw [dfsBitPos_right d hd w k hk1 h a ha, dfsBitPos_right d hd w k hk1 h b hb] at hab
      have h1 := dfsBitPos_inj d hd w (2 * k + 1) (by omega) (by omega) hab
      have hval := congrArg Fin.val h1; dsimp only at hval
      exact Fin.ext (by omega)
  · conv_lhs at hab => unfold dfsBitPos; rw [dif_neg h]
    conv_rhs at hab => unfold dfsBitPos; rw [dif_neg h]
    have h2 := eq_of_heq (Sigma.ext_iff.mp hab).2
    have hval : a.1 = b.1 := by simpa only [Fin.val_cast] using congrArg Fin.val h2
    exact Fin.ext hval
termination_by k => 2 * d - k

private noncomputable def dfsRootEquiv (d : ℕ) (hd : 1 ≤ d) (w : Fin d → ℕ) :
    Fin (subWNode d hd w 1 (by omega) (by omega)) ≃ Σ p : Fin d, Fin (w p) :=
  Equiv.ofBijective (dfsBitPos d hd w 1 (by omega) (by omega))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨dfsBitPos_inj d hd w 1 (by omega) (by omega), by
        rw [Fintype.card_fin, Fintype.card_sigma]
        simp only [Fintype.card_fin]
        exact subWNode_root d hd w⟩)

/-! ## Section 1 (Part 1): Explicit Slice-Preserving Binary Relay Tree on a Masked Network -/

private structure MaskedRelayData where
  H : ℕ
  E : ℕ
  μ : ℕ
  D_rel : ℕ
  S_split : ℕ
  hD_rel : 1 ≤ D_rel
  hS : 1 ≤ S_split
  src : Fin E → Fin H
  dst : Fin E → Fin H
  shift : Fin E → (Fin μ → Bool)
  width : Fin E → (Fin μ → Bool) → ℕ
  isKeep : Fin E → Bool
  hNoLoop : ∀ e, src e ≠ dst e
  hKeepDeg : ∀ v : Fin H,
    (Finset.univ.filter fun e => isKeep e = true ∧ src e = v).card +
    (Finset.univ.filter fun e => isKeep e = true ∧ dst e = v).card ≤ 3
  hRelDeg : ∀ v : Fin H,
    (Finset.univ.filter fun e => isKeep e = false ∧ src e = v).card +
    (Finset.univ.filter fun e => isKeep e = false ∧ dst e = v).card ≤ D_rel

namespace MaskedRelayData

variable (R : MaskedRelayData)

private def relWidth (v : Fin R.H) (x : Fin R.μ → Bool) : ℕ :=
  (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false ∧ R.src e = v), R.width e x) +
  (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false ∧ R.dst e = v),
    R.width e (xorVec x (R.shift e)))

private def keepWidth (v : Fin R.H) (x : Fin R.μ → Bool) : ℕ :=
  (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.src e = v), R.width e x) +
  (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.dst e = v),
    R.width e (xorVec x (R.shift e)))

private def L_t : ℕ := 1 + Nat.clog 2 R.D_rel

private abbrev RP (v : Fin R.H) :=
  (Σ' (e : Fin R.E) (_ : R.isKeep e = false), R.src e = v) ⊕
  (Σ' (e : Fin R.E) (_ : R.isKeep e = false), R.dst e = v)

private noncomputable def dRel (v : Fin R.H) : ℕ := Fintype.card (R.RP v)

private noncomputable def eRP (v : Fin R.H) : R.RP v ≃ Fin (R.dRel v) :=
  Fintype.equivFin (R.RP v)

private lemma dRel_le (v : Fin R.H) : R.dRel v ≤ R.D_rel := by
  dsimp only [dRel, RP]
  rw [Fintype.card_sum]
  have h1 : Fintype.card (Σ' (e : Fin R.E) (_ : R.isKeep e = false), R.src e = v) =
      (Finset.univ.filter fun e : Fin R.E => R.isKeep e = false ∧ R.src e = v).card := by
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    exact { toFun := fun ⟨e, h1, h2⟩ => ⟨e, ⟨h1, h2⟩⟩
            invFun := fun ⟨e, h1, h2⟩ => ⟨e, h1, h2⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
  have h2 : Fintype.card (Σ' (e : Fin R.E) (_ : R.isKeep e = false), R.dst e = v) =
      (Finset.univ.filter fun e : Fin R.E => R.isKeep e = false ∧ R.dst e = v).card := by
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    exact { toFun := fun ⟨e, h1, h2⟩ => ⟨e, ⟨h1, h2⟩⟩
            invFun := fun ⟨e, h1, h2⟩ => ⟨e, h1, h2⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [h1, h2]; exact R.hRelDeg v

private noncomputable def treeSz (v : Fin R.H) : ℕ :=
  if R.dRel v = 0 then 0 else 2 * R.dRel v - 1

private lemma dRel_pos_of_tree {v : Fin R.H} (i : Fin (R.treeSz v)) : 1 ≤ R.dRel v := by
  have hi := i.2; dsimp only [treeSz] at hi; split_ifs at hi with h0 <;> omega

private lemma treeSz_eq_of_pos {v : Fin R.H} (h : 1 ≤ R.dRel v) :
    R.treeSz v = 2 * R.dRel v - 1 := by
  dsimp only [treeSz]; rw [if_neg (by omega)]

private abbrev HostT := Fin R.H ⊕ Σ v : Fin R.H, Fin (R.treeSz v)

private noncomputable def H_out : ℕ := Fintype.card R.HostT

private noncomputable def eHost : R.HostT ≃ Fin R.H_out := Fintype.equivFin R.HostT

private noncomputable def origHost : Fin R.H ↪ Fin R.H_out :=
  ⟨fun v => R.eHost (Sum.inl v), fun _ _ h => Sum.inl.inj (R.eHost.injective h)⟩

private lemma origHost_apply (v : Fin R.H) : R.origHost v = R.eHost (Sum.inl v) := rfl

private noncomputable def relayHost (v : Fin R.H) (i : Fin (R.treeSz v)) : Fin R.H_out :=
  R.eHost (Sum.inr ⟨v, i⟩)

private noncomputable def relayRoot (h : Fin R.H_out) : Fin R.H :=
  match R.eHost.symm h with
  | Sum.inl v => v
  | Sum.inr ⟨v, _⟩ => v

private def numSlotsT : R.HostT → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => R.S_split

private noncomputable def numSlots (h : Fin R.H_out) : ℕ :=
  R.numSlotsT (R.eHost.symm h)

private abbrev Slot := Σ h : Fin R.H_out, Fin (R.numSlots h)

private lemma numSlots_orig (v : Fin R.H) : R.numSlots (R.origHost v) = 1 := by
  dsimp only [numSlots]; rw [origHost_apply, R.eHost.symm_apply_apply]; rfl

private lemma numSlots_relay (v : Fin R.H) (i : Fin (R.treeSz v)) :
    R.numSlots (R.relayHost v i) = R.S_split := by
  dsimp only [numSlots, relayHost]; rw [R.eHost.symm_apply_apply]; rfl

private noncomputable def origSlot (v : Fin R.H) : R.Slot :=
  ⟨R.origHost v, ⟨0, by rw [R.numSlots_orig v]; omega⟩⟩

private noncomputable def relaySlot (v : Fin R.H) (i : Fin (R.treeSz v)) (s : Fin R.S_split) :
    R.Slot :=
  ⟨R.relayHost v i, s.cast (R.numSlots_relay v i).symm⟩

private lemma relaySlot_inj {v₁ v₂ : Fin R.H} {i₁ : Fin (R.treeSz v₁)} {i₂ : Fin (R.treeSz v₂)}
    {s₁ s₂ : Fin R.S_split} (h : R.relaySlot v₁ i₁ s₁ = R.relaySlot v₂ i₂ s₂) :
    v₁ = v₂ ∧ HEq i₁ i₂ ∧ s₁ = s₂ := by
  have h1 : R.relayHost v₁ i₁ = R.relayHost v₂ i₂ := congrArg Sigma.fst h
  have h2 := R.eHost.injective h1; injection h2 with hsig
  have hv : v₁ = v₂ := congrArg Sigma.fst hsig
  subst hv
  have hi : i₁ = i₂ := eq_of_heq (Sigma.ext_iff.mp hsig).2
  subst hi
  have hs_heq : HEq (s₁.cast (R.numSlots_relay v₁ i₁).symm)
      (s₂.cast (R.numSlots_relay v₁ i₁).symm) := (Sigma.ext_iff.mp h).2
  have hs_eq : s₁.cast (R.numSlots_relay v₁ i₁).symm = s₂.cast (R.numSlots_relay v₁ i₁).symm :=
    eq_of_heq hs_heq
  exact ⟨rfl, HEq.rfl, Fin.ext (by simpa using congrArg Fin.val hs_eq)⟩

private lemma origSlot_ne_relaySlot (u v : Fin R.H) (i : Fin (R.treeSz v)) (s : Fin R.S_split) :
    R.origSlot u ≠ R.relaySlot v i s := by
  intro h; have h1 : R.origHost u = R.relayHost v i := congrArg Sigma.fst h
  rw [origHost_apply] at h1; have := R.eHost.injective h1; cases this

private noncomputable def leafW (v : Fin R.H) (x : Fin R.μ → Bool) (p : Fin (R.dRel v)) : ℕ :=
  match (R.eRP v).symm p with
  | Sum.inl ⟨e, _, _⟩ => R.width e x
  | Sum.inr ⟨e, _, _⟩ => R.width e (xorVec x (R.shift e))

private lemma sum_leafW (v : Fin R.H) (x : Fin R.μ → Bool) :
    (∑ p : Fin (R.dRel v), R.leafW v x p) = R.relWidth v x := by
  rw [← Fintype.sum_equiv (R.eRP v) (fun rp => R.leafW v x (R.eRP v rp)) (R.leafW v x) (fun _ => rfl)]
  dsimp only [leafW]
  simp_rw [(R.eRP v).symm_apply_apply]
  rw [Fintype.sum_sum_type]
  dsimp only [relWidth]
  congr 1
  · let e1 : (Σ' (e : Fin R.E) (_ : R.isKeep e = false), R.src e = v) ≃
        { e : Fin R.E // R.isKeep e = false ∧ R.src e = v } :=
      { toFun := fun ⟨e, h1, h2⟩ => ⟨e, h1, h2⟩, invFun := fun ⟨e, h1, h2⟩ => ⟨e, h1, h2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Fintype.sum_equiv e1 _ (fun e => R.width e.1 x) (fun ⟨_, _, _⟩ => rfl)]
    exact (Finset.sum_subtype (Finset.univ.filter fun e => R.isKeep e = false ∧ R.src e = v)
      (fun _ => by simp) (fun e => R.width e x)).symm
  · let e2 : (Σ' (e : Fin R.E) (_ : R.isKeep e = false), R.dst e = v) ≃
        { e : Fin R.E // R.isKeep e = false ∧ R.dst e = v } :=
      { toFun := fun ⟨e, h1, h2⟩ => ⟨e, h1, h2⟩, invFun := fun ⟨e, h1, h2⟩ => ⟨e, h1, h2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Fintype.sum_equiv e2 _ (fun e => R.width e.1 (xorVec x (R.shift e.1))) (fun ⟨_, _, _⟩ => rfl)]
    exact (Finset.sum_subtype (Finset.univ.filter fun e => R.isKeep e = false ∧ R.dst e = v)
      (fun _ => by simp) (fun e => R.width e (xorVec x (R.shift e)))).symm

private noncomputable def nodeSubW (v : Fin R.H) (i : Fin (R.treeSz v)) (x : Fin R.μ → Bool) : ℕ :=
  have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
  have hlt : i.1 + 1 < 2 * R.dRel v := by have := i.2; have := R.treeSz_eq_of_pos hd; omega
  subWNode (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) hlt

private noncomputable def nodeOff (v : Fin R.H) (i : Fin (R.treeSz v)) (x : Fin R.μ → Bool) : ℕ :=
  have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
  have hlt : i.1 + 1 < 2 * R.dRel v := by have := i.2; have := R.treeSz_eq_of_pos hd; omega
  offNode (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) hlt

private noncomputable def nodeSliceW (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool) : ℕ :=
  sliceCount (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s

private noncomputable def leafIdx (v : Fin R.H) (p : Fin (R.dRel v)) : Fin (R.treeSz v) :=
  ⟨R.dRel v - 1 + p.1, by
    have hd : 1 ≤ R.dRel v := Nat.pos_of_ne_zero (by intro h0; have := p.2; omega)
    rw [R.treeSz_eq_of_pos hd]; omega⟩

private lemma nodeSubW_leaf (v : Fin R.H) (p : Fin (R.dRel v)) (x : Fin R.μ → Bool) :
    R.nodeSubW v (R.leafIdx v p) x = R.leafW v x p := by
  dsimp only [nodeSubW, leafIdx]
  have hd : 1 ≤ R.dRel v := Nat.pos_of_ne_zero (by intro h0; have := p.2; omega)
  have heq : R.dRel v - 1 + p.1 + 1 = R.dRel v + p.1 := by omega
  have hgen : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 * R.dRel v) (h : k = R.dRel v + p.1),
      subWNode (R.dRel v) hd (R.leafW v x) k hk1 hk2 = R.leafW v x p := by
    intro k hk1 hk2 h; subst h; exact subWNode_leaf (R.dRel v) hd (R.leafW v x) p
  exact hgen _ _ _ heq

private noncomputable def srcLeaf (e : Fin R.E) (hnk : R.isKeep e = false) :
    Fin (R.treeSz (R.src e)) :=
  R.leafIdx (R.src e) (R.eRP (R.src e) (Sum.inl ⟨e, hnk, rfl⟩))

private noncomputable def dstLeaf (e : Fin R.E) (hnk : R.isKeep e = false) :
    Fin (R.treeSz (R.dst e)) :=
  R.leafIdx (R.dst e) (R.eRP (R.dst e) (Sum.inr ⟨e, hnk, rfl⟩))

private lemma nodeSubW_srcLeaf (e : Fin R.E) (hnk : R.isKeep e = false) (x : Fin R.μ → Bool) :
    R.nodeSubW (R.src e) (R.srcLeaf e hnk) x = R.width e x := by
  rw [srcLeaf, nodeSubW_leaf]; dsimp only [leafW]; rw [(R.eRP (R.src e)).symm_apply_apply]

private lemma nodeSubW_dstLeaf (e : Fin R.E) (hnk : R.isKeep e = false) (x : Fin R.μ → Bool) :
    R.nodeSubW (R.dst e) (R.dstLeaf e hnk) (xorVec x (R.shift e)) = R.width e x := by
  rw [dstLeaf, nodeSubW_leaf]; dsimp only [leafW]
  rw [(R.eRP (R.dst e)).symm_apply_apply]; dsimp only; rw [xorVec_invol]

private noncomputable def leafDelta (e : Fin R.E) (hnk : R.isKeep e = false)
    (x : Fin R.μ → Bool) (s₁ : Fin R.S_split) : Fin R.S_split :=
  sliceShift (R.nodeOff (R.src e) (R.srcLeaf e hnk) x)
    (R.nodeOff (R.dst e) (R.dstLeaf e hnk) (xorVec x (R.shift e))) R.S_split R.hS s₁

private lemma nodeSliceW_leaf_eq (e : Fin R.E) (hnk : R.isKeep e = false)
    (x : Fin R.μ → Bool) (s₁ : Fin R.S_split) :
    R.nodeSliceW (R.dst e) (R.dstLeaf e hnk) (R.leafDelta e hnk x s₁) (xorVec x (R.shift e)) =
      R.nodeSliceW (R.src e) (R.srcLeaf e hnk) s₁ x := by
  dsimp only [nodeSliceW, leafDelta]
  rw [R.nodeSubW_srcLeaf e hnk x, R.nodeSubW_dstLeaf e hnk x]
  exact sliceCount_shift_mod _ _ _ R.S_split R.hS s₁

private noncomputable def adjT (a b : R.HostT) : Prop :=
  match a, b with
  | Sum.inl u, Sum.inl v =>
      ∃ e : Fin R.E, R.isKeep e = true ∧ ((R.src e = u ∧ R.dst e = v) ∨ (R.dst e = u ∧ R.src e = v))
  | Sum.inl u, Sum.inr ⟨v, i⟩ => u = v ∧ i.1 = 0
  | Sum.inr ⟨v, i⟩, Sum.inl u => u = v ∧ i.1 = 0
  | Sum.inr ⟨u, i⟩, Sum.inr ⟨v, j⟩ =>
      (u = v ∧ ((j.1 + 1) / 2 = i.1 + 1 ∨ (i.1 + 1) / 2 = j.1 + 1)) ∨
      ∃ (e : Fin R.E) (hnk : R.isKeep e = false),
        (∃ hs : R.src e = u, ∃ hd : R.dst e = v,
          i = R.leafIdx u (R.eRP u (Sum.inl ⟨e, hnk, hs⟩)) ∧
          j = R.leafIdx v (R.eRP v (Sum.inr ⟨e, hnk, hd⟩))) ∨
        (∃ hd : R.dst e = u, ∃ hs : R.src e = v,
          i = R.leafIdx u (R.eRP u (Sum.inr ⟨e, hnk, hd⟩)) ∧
          j = R.leafIdx v (R.eRP v (Sum.inl ⟨e, hnk, hs⟩)))

private noncomputable def adj (h₁ h₂ : Fin R.H_out) : Bool :=
  decide (R.adjT (R.eHost.symm h₁) (R.eHost.symm h₂))

private lemma host_props :
    R.H_out ≤ R.H * (1 + 2 * R.D_rel) ∧
    (∀ h₁ h₂, R.adj h₁ h₂ = R.adj h₂ h₁) ∧
    (∀ h₁, R.adj h₁ h₁ = false) ∧
    (∀ h₁, (Finset.univ.filter fun h₂ => R.adj h₁ h₂ = true).card ≤ 4) ∧
    (∀ v, R.relayRoot (R.origHost v) = v) ∧
    (∀ v, R.numSlots (R.origHost v) = 1) ∧
    (∀ h, h ∉ Set.range R.origHost → R.numSlots h = R.S_split) ∧
    (∀ h, 1 ≤ R.numSlots h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [H_out, HostT]
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hsum : ∑ v : Fin R.H, R.treeSz v ≤ R.H * (2 * R.D_rel) := by
      calc ∑ v : Fin R.H, R.treeSz v ≤ ∑ _v : Fin R.H, 2 * R.D_rel :=
            Finset.sum_le_sum fun v _ => by
              have := R.dRel_le v; dsimp only [treeSz]; split_ifs <;> omega
        _ = R.H * (2 * R.D_rel) := by simp
    nlinarith
  · intro h₁ h₂; dsimp only [adj]; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hsymT : ∀ a b : R.HostT, R.adjT a b → R.adjT b a := by
      intro a b hab
      rcases a with u | ⟨u, i⟩ <;> rcases b with v | ⟨v, j⟩
      · rcases hab with ⟨e, hk, h | h⟩
        · exact ⟨e, hk, Or.inr ⟨h.2, h.1⟩⟩
        · exact ⟨e, hk, Or.inl ⟨h.2, h.1⟩⟩
      · exact hab
      · exact hab
      · rcases hab with ⟨rfl, h | h⟩ | ⟨e, hnk, ⟨hs, hd, hi, hj⟩ | ⟨hd, hs, hi, hj⟩⟩
        · exact Or.inl ⟨rfl, Or.inr h⟩
        · exact Or.inl ⟨rfl, Or.inl h⟩
        · exact Or.inr ⟨e, hnk, Or.inr ⟨hd, hs, hj, hi⟩⟩
        · exact Or.inr ⟨e, hnk, Or.inl ⟨hs, hd, hj, hi⟩⟩
    exact ⟨hsymT _ _, hsymT _ _⟩
  · intro h₁; dsimp only [adj]; rw [decide_eq_false_iff_not]
    cases h : R.eHost.symm h₁ with
    | inl u =>
      rintro ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact R.hNoLoop e (h1.trans h2.symm)
      · exact R.hNoLoop e (h2.trans h1.symm)
    | inr ui =>
      rcases ui with ⟨u, i⟩
      rintro (⟨_, h1 | h1⟩ | ⟨e, _, ⟨hs, hd, _, _⟩ | ⟨hd, hs, _, _⟩⟩)
      · omega
      · omega
      · exact R.hNoLoop e (hs.trans hd.symm)
      · exact R.hNoLoop e (hs.trans hd.symm)
  · intro h₁
    have hcard : (Finset.univ.filter fun h₂ => R.adj h₁ h₂ = true).card =
        (Finset.univ.filter fun b : R.HostT => R.adjT (R.eHost.symm h₁) b).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨h₂, hh⟩ => ⟨R.eHost.symm h₂, by
            dsimp only [adj] at hh; exact of_decide_eq_true hh⟩
          invFun := fun ⟨b, hb⟩ => ⟨R.eHost b, by
            dsimp only [adj]; rw [R.eHost.symm_apply_apply]; exact decide_eq_true hb⟩
          left_inv := fun ⟨h₂, _⟩ => Subtype.ext (R.eHost.apply_symm_apply h₂)
          right_inv := fun ⟨b, _⟩ => Subtype.ext (R.eHost.symm_apply_apply b) }
    rw [hcard]
    cases R.eHost.symm h₁ with
    | inl u =>
      let S1 : Finset R.HostT :=
        ((Finset.univ.filter fun e : Fin R.E => R.isKeep e = true ∧ R.src e = u).image
          (fun e => Sum.inl (R.dst e))) ∪
        ((Finset.univ.filter fun e : Fin R.E => R.isKeep e = true ∧ R.dst e = u).image
          (fun e => Sum.inl (R.src e)))
      let S2 : Finset R.HostT :=
        if hpos : 0 < R.treeSz u then {Sum.inr ⟨u, ⟨0, hpos⟩⟩} else ∅
      have hsub : (Finset.univ.filter fun b : R.HostT => R.adjT (Sum.inl u) b) ⊆ S1 ∪ S2 := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rcases b with v | ⟨v, i⟩
        · rcases hb with ⟨e, hk, ⟨hs, hd⟩ | ⟨hd, hs⟩⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hs⟩, by rw [hd]⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hd⟩, by rw [hs]⟩))
        · rcases hb with ⟨rfl, hi0⟩
          have hpos : 0 < R.treeSz u := Nat.pos_of_ne_zero (by have := i.2; omega)
          refine Finset.mem_union_right _ ?_
          dsimp only [S2]; rw [dif_pos hpos, Finset.mem_singleton]
          congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hi0))
      calc (Finset.univ.filter fun b : R.HostT => R.adjT (Sum.inl u) b).card
          ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
        _ ≤ S1.card + S2.card := Finset.card_union_le _ _
        _ ≤ ((Finset.univ.filter fun e => R.isKeep e = true ∧ R.src e = u).card +
             (Finset.univ.filter fun e => R.isKeep e = true ∧ R.dst e = u).card) + 1 := by
            have hS1 : S1.card ≤ (Finset.univ.filter fun e => R.isKeep e = true ∧ R.src e = u).card +
                (Finset.univ.filter fun e => R.isKeep e = true ∧ R.dst e = u).card :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
            have hS2 : S2.card ≤ 1 := by dsimp only [S2]; split_ifs <;> simp
            omega
        _ ≤ 4 := by have := R.hKeepDeg u; omega
    | inr ui =>
      rcases ui with ⟨u, i⟩
      have hd : 1 ≤ R.dRel u := R.dRel_pos_of_tree i
      have htsz : R.treeSz u = 2 * R.dRel u - 1 := R.treeSz_eq_of_pos hd
      let par : R.HostT :=
        if hi0 : i.1 = 0 then Sum.inl u else Sum.inr ⟨u, ⟨(i.1 + 1) / 2 - 1, by omega⟩⟩
      by_cases hint : i.1 + 1 < R.dRel u
      · let cL : R.HostT := Sum.inr ⟨u, ⟨2 * (i.1 + 1) - 1, by omega⟩⟩
        let cR : R.HostT := Sum.inr ⟨u, ⟨2 * (i.1 + 1), by omega⟩⟩
        have hsub : (Finset.univ.filter fun b : R.HostT => R.adjT (Sum.inr ⟨u, i⟩) b) ⊆ {par, cL, cR} := by
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          rcases b with v | ⟨v, j⟩
          · rcases hb with ⟨rfl, hi0⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]; left
            dsimp only [par]; rw [dif_pos hi0]
          · rcases hb with ⟨rfl, hchild | hpar⟩ | ⟨e, hnk, ⟨hs, _, hi, _⟩ | ⟨hd', _, hi, _⟩⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton]; right
              have hj : j.1 = 2 * (i.1 + 1) - 1 ∨ j.1 = 2 * (i.1 + 1) := by omega
              rcases hj with hj | hj
              · left; dsimp only [cL]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
              · right; dsimp only [cR]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
            · simp only [Finset.mem_insert, Finset.mem_singleton]; left
              have hi0 : i.1 ≠ 0 := by omega
              dsimp only [par]; rw [dif_neg hi0]; congr 1
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
            · exfalso; have := congrArg Fin.val hi; dsimp only [leafIdx] at this; omega
            · exfalso; have := congrArg Fin.val hi; dsimp only [leafIdx] at this; omega
        calc (Finset.univ.filter fun b : R.HostT => R.adjT (Sum.inr ⟨u, i⟩) b).card
            ≤ ({par, cL, cR} : Finset R.HostT).card := Finset.card_le_card hsub
          _ ≤ 3 := by
              calc ({par, cL, cR} : Finset R.HostT).card ≤ ({cL, cR} : Finset R.HostT).card + 1 :=
                    Finset.card_insert_le _ _
                _ ≤ 2 + 1 := Nat.add_le_add_right (Finset.card_le_two) 1
                _ = 3 := rfl
          _ ≤ 4 := by omega
      · let p : Fin (R.dRel u) := ⟨i.1 + 1 - R.dRel u, by omega⟩
        let partner : R.HostT :=
          match (R.eRP u).symm p with
          | Sum.inl ⟨e, hnk, _⟩ => Sum.inr ⟨R.dst e, R.dstLeaf e hnk⟩
          | Sum.inr ⟨e, hnk, _⟩ => Sum.inr ⟨R.src e, R.srcLeaf e hnk⟩
        have hsub : (Finset.univ.filter fun b : R.HostT => R.adjT (Sum.inr ⟨u, i⟩) b) ⊆ {par, partner} := by
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          rcases b with v | ⟨v, j⟩
          · rcases hb with ⟨rfl, hi0⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]; left
            dsimp only [par]; rw [dif_pos hi0]
          · rcases hb with ⟨rfl, hchild | hpar⟩ | ⟨e, hnk, ⟨hs, hd', hi, hj⟩ | ⟨hd', hs, hi, hj⟩⟩
            · exfalso; have := j.2; omega
            · simp only [Finset.mem_insert, Finset.mem_singleton]; left
              have hi0 : i.1 ≠ 0 := by omega
              dsimp only [par]; rw [dif_neg hi0]; congr 1
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
            · simp only [Finset.mem_insert, Finset.mem_singleton]; right
              have hp : p = R.eRP u (Sum.inl ⟨e, hnk, hs⟩) := by
                ext; have := congrArg Fin.val hi; dsimp only [leafIdx, p] at this ⊢; omega
              dsimp only [partner]; rw [hp, (R.eRP u).symm_apply_apply]
              subst hd'; rw [hj]; rfl
            · simp only [Finset.mem_insert, Finset.mem_singleton]; right
              have hp : p = R.eRP u (Sum.inr ⟨e, hnk, hd'⟩) := by
                ext; have := congrArg Fin.val hi; dsimp only [leafIdx, p] at this ⊢; omega
              dsimp only [partner]; rw [hp, (R.eRP u).symm_apply_apply]
              subst hs; rw [hj]; rfl
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega))
  · intro v; dsimp only [relayRoot]; rw [origHost_apply, R.eHost.symm_apply_apply]
  · exact R.numSlots_orig
  · intro h hnot; dsimp only [numSlots]
    cases hh : R.eHost.symm h with
    | inl v =>
      exfalso; apply hnot; refine ⟨v, ?_⟩
      rw [origHost_apply]; exact R.eHost.symm.injective ((R.eHost.symm_apply_apply _).trans hh.symm)
    | inr _ => rfl
  · intro h; dsimp only [numSlots]
    cases R.eHost.symm h with
    | inl _ => exact le_rfl
    | inr _ => exact R.hS

private abbrev EdgeT :=
  { e : Fin R.E // R.isKeep e = true } ⊕
  (Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin R.S_split × Fin R.S_split) ⊕
  (Σ (v : Fin R.H), Fin (R.treeSz v) × Fin R.S_split)

private noncomputable def E_out : ℕ := Fintype.card R.EdgeT

private noncomputable def eEdge : R.EdgeT ≃ Fin R.E_out := Fintype.equivFin R.EdgeT

private noncomputable def srcT : R.EdgeT → R.Slot
  | Sum.inl ⟨e, _⟩ => R.origSlot (R.src e)
  | Sum.inr (Sum.inl ⟨e, hnk, s₁, _⟩) => R.relaySlot (R.src e) (R.srcLeaf e hnk) s₁
  | Sum.inr (Sum.inr ⟨v, i, s⟩) => R.relaySlot v i s

private noncomputable def dstT : R.EdgeT → R.Slot
  | Sum.inl ⟨e, _⟩ => R.origSlot (R.dst e)
  | Sum.inr (Sum.inl ⟨e, hnk, _, s₂⟩) => R.relaySlot (R.dst e) (R.dstLeaf e hnk) s₂
  | Sum.inr (Sum.inr ⟨v, i, s⟩) =>
      if hi0 : i.1 = 0 then R.origSlot v
      else
        have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
        have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
        R.relaySlot v ⟨(i.1 + 1) / 2 - 1, by have := i.2; omega⟩ s

private def shiftT : R.EdgeT → (Fin R.μ → Bool)
  | Sum.inl ⟨e, _⟩ => R.shift e
  | Sum.inr (Sum.inl ⟨e, _, _, _⟩) => R.shift e
  | Sum.inr (Sum.inr _) => fun _ => false

private noncomputable def widthT : R.EdgeT → (Fin R.μ → Bool) → ℕ
  | Sum.inl ⟨e, _⟩, x => R.width e x
  | Sum.inr (Sum.inl ⟨e, hnk, s₁, s₂⟩), x =>
      if s₂ = R.leafDelta e hnk x s₁ then R.nodeSliceW (R.src e) (R.srcLeaf e hnk) s₁ x else 0
  | Sum.inr (Sum.inr ⟨v, i, s⟩), x => R.nodeSliceW v i s x

private noncomputable def src_out (e' : Fin R.E_out) : R.Slot := R.srcT (R.eEdge.symm e')
private noncomputable def dst_out (e' : Fin R.E_out) : R.Slot := R.dstT (R.eEdge.symm e')
private noncomputable def shift_out (e' : Fin R.E_out) : Fin R.μ → Bool := R.shiftT (R.eEdge.symm e')
private noncomputable def width_out (e' : Fin R.E_out) (x : Fin R.μ → Bool) : ℕ :=
  R.widthT (R.eEdge.symm e') x

private lemma src_out_eEdge (eT : R.EdgeT) : R.src_out (R.eEdge eT) = R.srcT eT := by
  dsimp only [src_out]; rw [R.eEdge.symm_apply_apply]

private lemma dst_out_eEdge (eT : R.EdgeT) : R.dst_out (R.eEdge eT) = R.dstT eT := by
  dsimp only [dst_out]; rw [R.eEdge.symm_apply_apply]

private lemma shift_out_eEdge (eT : R.EdgeT) : R.shift_out (R.eEdge eT) = R.shiftT eT := by
  dsimp only [shift_out]; rw [R.eEdge.symm_apply_apply]

private lemma width_out_eEdge (eT : R.EdgeT) (x : Fin R.μ → Bool) :
    R.width_out (R.eEdge eT) x = R.widthT eT x := by
  dsimp only [width_out]; rw [R.eEdge.symm_apply_apply]

private lemma edge_adj :
    ∀ e' : Fin R.E_out,
      (R.src_out e').1 ≠ (R.dst_out e').1 ∧ R.adj (R.src_out e').1 (R.dst_out e').1 = true := by
  intro e'; dsimp only [src_out, dst_out, adj]
  generalize R.eEdge.symm e' = eT
  rcases eT with ⟨e, hk⟩ | ⟨e, hnk, s₁, s₂⟩ | ⟨v, i, s⟩
  · dsimp only [srcT, dstT, origSlot]
    refine ⟨fun h => R.hNoLoop e (R.origHost.injective h), ?_⟩
    simp only [origHost_apply, R.eHost.symm_apply_apply, decide_eq_true_eq, adjT]
    exact ⟨e, hk, Or.inl ⟨rfl, rfl⟩⟩
  · dsimp only [srcT, dstT, relaySlot, relayHost]
    refine ⟨fun h => ?_, ?_⟩
    · have h1 := R.eHost.injective h; injection h1 with hsig
      exact R.hNoLoop e (congrArg Sigma.fst hsig)
    · simp only [R.eHost.symm_apply_apply, decide_eq_true_eq, adjT]
      exact Or.inr ⟨e, hnk, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · dsimp only [srcT, dstT]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceDIte, relaySlot, origSlot, relayHost]
      refine ⟨fun h => ?_, ?_⟩
      · rw [origHost_apply] at h; have := R.eHost.injective h; cases this
      · simp only [origHost_apply, R.eHost.symm_apply_apply, decide_eq_true_eq, adjT]
        exact ⟨trivial, hi0⟩
    · simp only [hi0, ↓reduceDIte, relaySlot, relayHost]
      refine ⟨fun h => ?_, ?_⟩
      · have h1 := R.eHost.injective h; injection h1 with hsig
        have hi := eq_of_heq (Sigma.ext_iff.mp hsig).2
        have hval := congrArg Fin.val hi; dsimp only at hval; omega
      · simp only [R.eHost.symm_apply_apply, decide_eq_true_eq, adjT]
        exact Or.inl ⟨trivial, Or.inr (by omega)⟩

private lemma incPairs_card_le_four (h₁ : Fin R.H_out) :
    ((Finset.univ.filter fun e' : Fin R.E_out =>
      (R.src_out e').1 = h₁ ∨ (R.dst_out e').1 = h₁).image
        (fun e' => (if (R.src_out e').1 = h₁ then (R.dst_out e').1 else (R.src_out e').1,
          R.shift_out e'))).card ≤ 4 := by
  have hp := R.host_props
  cases hh : R.eHost.symm h₁ with
  | inl v =>
    have hh1 : h₁ = R.origHost v := by
      rw [origHost_apply]; exact R.eHost.symm.injective (hh.trans (R.eHost.symm_apply_apply _).symm)
    subst hh1
    let S1 := (Finset.univ.filter fun e : Fin R.E => R.isKeep e = true ∧ R.src e = v).image
      (fun e => (R.origHost (R.dst e), R.shift e))
    let S2 := (Finset.univ.filter fun e : Fin R.E => R.isKeep e = true ∧ R.dst e = v).image
      (fun e => (R.origHost (R.src e), R.shift e))
    let S3 : Finset (Fin R.H_out × (Fin R.μ → Bool)) :=
      if h0 : 0 < R.treeSz v then {(R.relayHost v ⟨0, h0⟩, fun _ => false)} else ∅
    have hsub : ((Finset.univ.filter fun e' : Fin R.E_out =>
        (R.src_out e').1 = R.origHost v ∨ (R.dst_out e').1 = R.origHost v).image
          (fun e' => (if (R.src_out e').1 = R.origHost v then (R.dst_out e').1 else (R.src_out e').1,
            R.shift_out e'))) ⊆ (S1 ∪ S2) ∪ S3 := by
      intro pr hpr
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hpr
      rcases hpr with ⟨e', hinc, rfl⟩
      dsimp only [src_out, dst_out, shift_out] at hinc ⊢
      have hgen : ∀ eT : R.EdgeT,
          (R.srcT eT).1 = R.origHost v ∨ (R.dstT eT).1 = R.origHost v →
          (if (R.srcT eT).1 = R.origHost v then (R.dstT eT).1 else (R.srcT eT).1, R.shiftT eT) ∈
            (S1 ∪ S2) ∪ S3 := by
        rintro (⟨e, hk⟩ | ⟨e, hnk, s₁, s₂⟩ | ⟨v', i, s⟩) hinc'
        · dsimp only [srcT, dstT, shiftT, origSlot] at hinc' ⊢
          rcases hinc' with hs | hd'
          · have hs' : R.src e = v := R.origHost.injective hs
            simp only [hs, ↓reduceIte]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hs'⟩, rfl⟩))
          · have hd0 : R.dst e = v := R.origHost.injective hd'
            have hne : R.origHost (R.src e) ≠ R.origHost v := fun h =>
              R.hNoLoop e ((R.origHost.injective h).trans hd0.symm)
            simp only [hne, ↓reduceIte]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hd0⟩, rfl⟩))
        · exfalso; dsimp only [srcT, dstT, relaySlot, relayHost] at hinc'
          rcases hinc' with h | h <;> (rw [origHost_apply] at h; cases R.eHost.injective h)
        · dsimp only [srcT, dstT, shiftT, relaySlot, relayHost] at hinc' ⊢
          have hne : R.eHost (Sum.inr ⟨v', i⟩) ≠ R.origHost v := by
            rw [origHost_apply]; intro h; cases R.eHost.injective h
          rcases hinc' with h | h
          · exact absurd h hne
          · simp only [hne, ↓reduceIte]
            by_cases hi0 : i.1 = 0
            · simp only [hi0, ↓reduceDIte, origSlot] at h
              have hv' : v' = v := R.origHost.injective h
              subst hv'
              have h0 : 0 < R.treeSz v' := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
              have hi : i = ⟨0, h0⟩ := Fin.ext hi0
              subst hi
              refine Finset.mem_union_right _ ?_
              dsimp only [S3]; rw [dif_pos h0]; exact Finset.mem_singleton_self _
            · simp only [hi0, ↓reduceDIte] at h
              rw [origHost_apply] at h; cases R.eHost.injective h
      exact hgen (R.eEdge.symm e') hinc
    have hcard : ((S1 ∪ S2) ∪ S3).card ≤ 4 := by
      have h12 : (S1 ∪ S2).card ≤ 3 :=
        (Finset.card_union_le S1 S2).trans
          ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (R.hKeepDeg v))
      have h3 : S3.card ≤ 1 := by
        dsimp only [S3]; split_ifs <;> simp
      exact (Finset.card_union_le _ _).trans (by omega)
    exact (Finset.card_le_card hsub).trans hcard
  | inr vi =>
    rcases vi with ⟨v, i⟩
    have hh1 : h₁ = R.relayHost v i := by
      dsimp only [relayHost]; exact R.eHost.symm.injective (hh.trans (R.eHost.symm_apply_apply _).symm)
    subst hh1
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    by_cases hint : i.1 + 1 < R.dRel v
    · have hsub : ((Finset.univ.filter fun e' : Fin R.E_out =>
          (R.src_out e').1 = R.relayHost v i ∨ (R.dst_out e').1 = R.relayHost v i).image
            (fun e' => (if (R.src_out e').1 = R.relayHost v i then (R.dst_out e').1 else (R.src_out e').1,
              R.shift_out e'))) ⊆
          (Finset.univ.filter fun h₂ : Fin R.H_out => R.adj (R.relayHost v i) h₂ = true).image
            (fun h₂ => (h₂, fun _ => false)) := by
        intro pr hpr
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hpr ⊢
        rcases hpr with ⟨e', hinc, rfl⟩
        have hadj := (R.edge_adj e').2
        have hsh0 : R.shift_out e' = fun _ => false := by
          dsimp only [src_out, dst_out, shift_out] at hinc ⊢
          revert hinc; generalize R.eEdge.symm e' = eT; intro hinc
          rcases eT with ⟨e, hk⟩ | ⟨e, hnk, s₁, s₂⟩ | ⟨v', i', s⟩
          · exfalso; dsimp only [srcT, dstT, origSlot, relayHost] at hinc
            rcases hinc with h | h <;> (rw [origHost_apply] at h; cases R.eHost.injective h)
          · exfalso; dsimp only [srcT, dstT, relaySlot, relayHost] at hinc
            rcases hinc with h | h
            · have h1 := R.eHost.injective h; injection h1 with hsig
              rcases Sigma.ext_iff.mp hsig with ⟨hv, hi_eq⟩
              subst hv; have hi' := eq_of_heq hi_eq
              have hval := congrArg Fin.val hi'; dsimp only [srcLeaf, leafIdx] at hval hint; omega
            · have h1 := R.eHost.injective h; injection h1 with hsig
              rcases Sigma.ext_iff.mp hsig with ⟨hv, hi_eq⟩
              subst hv; have hi' := eq_of_heq hi_eq
              have hval := congrArg Fin.val hi'; dsimp only [dstLeaf, leafIdx] at hval hint; omega
          · rfl
        refine ⟨if (R.src_out e').1 = R.relayHost v i then (R.dst_out e').1 else (R.src_out e').1, ?_, ?_⟩
        · split_ifs with hs
          · rwa [← hs]
          · have hd' : (R.dst_out e').1 = R.relayHost v i := hinc.resolve_left hs
            rw [hp.2.1, ← hd']; exact hadj
        · rw [hsh0]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hp.2.2.2.1 _))
    · let p : Fin (R.dRel v) := ⟨i.1 + 1 - R.dRel v, by have := i.2; omega⟩
      let par : Fin R.H_out :=
        if hi0 : i.1 = 0 then R.origHost v
        else R.relayHost v ⟨(i.1 + 1) / 2 - 1, by have := i.2; omega⟩
      let partner : Fin R.H_out × (Fin R.μ → Bool) :=
        match (R.eRP v).symm p with
        | Sum.inl ⟨e, hnk, _⟩ => (R.relayHost (R.dst e) (R.dstLeaf e hnk), R.shift e)
        | Sum.inr ⟨e, hnk, _⟩ => (R.relayHost (R.src e) (R.srcLeaf e hnk), R.shift e)
      have hsub : ((Finset.univ.filter fun e' : Fin R.E_out =>
          (R.src_out e').1 = R.relayHost v i ∨ (R.dst_out e').1 = R.relayHost v i).image
            (fun e' => (if (R.src_out e').1 = R.relayHost v i then (R.dst_out e').1 else (R.src_out e').1,
              R.shift_out e'))) ⊆ {(par, (fun _ : Fin R.μ => false)), partner} := by
        intro pr hpr
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hpr
        rcases hpr with ⟨e', hinc, rfl⟩
        dsimp only [src_out, dst_out, shift_out] at hinc ⊢
        have hgen : ∀ eT : R.EdgeT,
            (R.srcT eT).1 = R.relayHost v i ∨ (R.dstT eT).1 = R.relayHost v i →
            (if (R.srcT eT).1 = R.relayHost v i then (R.dstT eT).1 else (R.srcT eT).1, R.shiftT eT) ∈
              ({(par, (fun _ : Fin R.μ => false)), partner} : Finset _) := by
          rintro (⟨e, hk⟩ | ⟨e, hnk, s₁, s₂⟩ | ⟨v', i', s⟩) hinc'
          · exfalso; dsimp only [srcT, dstT, origSlot, relayHost] at hinc'
            rcases hinc' with h | h <;> (rw [origHost_apply] at h; cases R.eHost.injective h)
          · simp only [Finset.mem_insert, Finset.mem_singleton]; right
            dsimp only [srcT, dstT, shiftT, relaySlot, relayHost] at hinc' ⊢
            rcases hinc' with hs | hd'
            · simp only [hs, ↓reduceIte]
              have h1 := R.eHost.injective hs; injection h1 with hsig
              rcases Sigma.ext_iff.mp hsig with ⟨hv, hi_eq⟩
              subst hv; have hi' := eq_of_heq hi_eq
              have hp_eq : p = R.eRP (R.src e) (Sum.inl ⟨e, hnk, rfl⟩) := by
                ext; have hval := congrArg Fin.val hi'; dsimp only [p, srcLeaf, leafIdx] at hval ⊢; omega
              dsimp only [partner]; rw [hp_eq, (R.eRP _).symm_apply_apply]; rfl
            · have hne : R.eHost (Sum.inr ⟨R.src e, R.srcLeaf e hnk⟩) ≠ R.eHost (Sum.inr ⟨v, i⟩) := by
                intro h; have h1 := R.eHost.injective h; injection h1 with hsig1
                have h2 := R.eHost.injective hd'; injection h2 with hsig2
                exact R.hNoLoop e ((congrArg Sigma.fst hsig1).trans (congrArg Sigma.fst hsig2).symm)
              simp only [hne, ↓reduceIte]
              have h1 := R.eHost.injective hd'; injection h1 with hsig
              rcases Sigma.ext_iff.mp hsig with ⟨hv, hi_eq⟩
              subst hv; have hi' := eq_of_heq hi_eq
              have hp_eq : p = R.eRP (R.dst e) (Sum.inr ⟨e, hnk, rfl⟩) := by
                ext; have hval := congrArg Fin.val hi'; dsimp only [p, dstLeaf, leafIdx] at hval ⊢; omega
              dsimp only [partner]; rw [hp_eq, (R.eRP _).symm_apply_apply]; rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton]; left
            dsimp only [srcT, dstT, shiftT, relaySlot, relayHost] at hinc' ⊢
            rcases hinc' with hs | hd'
            · simp only [hs, ↓reduceIte]
              have h1 := R.eHost.injective hs; injection h1 with hsig
              rcases Sigma.ext_iff.mp hsig with ⟨hv, hi_eq⟩
              subst hv; have hi' := eq_of_heq hi_eq; subst hi'
              exact Prod.ext (by dsimp only [par]; split_ifs with hi0 <;> rfl) rfl
            · exfalso
              by_cases hi0' : i'.1 = 0
              · simp only [hi0', ↓reduceDIte, origSlot] at hd'
                rw [origHost_apply] at hd'; cases R.eHost.injective hd'
              · simp only [hi0', ↓reduceDIte] at hd'
                have h1 := R.eHost.injective hd'; injection h1 with hsig
                rcases Sigma.ext_iff.mp hsig with ⟨hv, hi_eq⟩
                subst hv; have hi' := eq_of_heq hi_eq
                have hval := congrArg Fin.val hi'; dsimp only at hval hint htsz
                have := i'.2; omega
        exact hgen (R.eEdge.symm e') hinc
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega))

/-- Helper: split a sum over `Fin R.E_out` into the 3 edge families of `R.EdgeT`. -/
private lemma sum_edge_split (f : Fin R.E_out → ℕ) :
    (∑ e' : Fin R.E_out, f e') =
      (∑ ek : { e : Fin R.E // R.isKeep e = true }, f (R.eEdge (Sum.inl ek))) +
      (∑ el : (Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin R.S_split × Fin R.S_split),
        f (R.eEdge (Sum.inr (Sum.inl el)))) +
      (∑ v : Fin R.H, ∑ i : Fin (R.treeSz v), ∑ s : Fin R.S_split,
        f (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩)))) := by
  rw [← Fintype.sum_equiv R.eEdge (fun eT => f (R.eEdge eT)) f (fun _ => rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, ← Nat.add_assoc]
  congr 1; exact Finset.sum_congr rfl fun v _ => Fintype.sum_prod_type _

private noncomputable def deg_out (h : Fin R.H_out) (s : Fin (R.numSlots h)) (x : Fin R.μ → Bool) : ℕ :=
  (∑ e' ∈ Finset.univ.filter (fun e' => R.src_out e' = ⟨h, s⟩), R.width_out e' x) +
  (∑ e' ∈ Finset.univ.filter (fun e' => R.dst_out e' = ⟨h, s⟩),
    R.width_out e' (xorVec x (R.shift_out e')))

private lemma deg_out_orig (v : Fin R.H) (s : Fin (R.numSlots (R.origHost v))) (x : Fin R.μ → Bool) :
    R.deg_out (R.origHost v) s x = R.keepWidth v x + R.relWidth v x := by
  have hs0 : (⟨R.origHost v, s⟩ : R.Slot) = R.origSlot v := by
    dsimp only [origSlot]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; have := s.2; have := R.numSlots_orig v; omega)))
  dsimp only [deg_out]; rw [hs0, Finset.sum_filter, Finset.sum_filter]
  rw [R.sum_edge_split, R.sum_edge_split]
  have hS_inl : (∑ ek : { e : Fin R.E // R.isKeep e = true },
      if R.src_out (R.eEdge (Sum.inl ek)) = R.origSlot v then
        R.width_out (R.eEdge (Sum.inl ek)) x else 0) =
      ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.src e = v), R.width e x := by
    have hcongr : ∀ ek : { e : Fin R.E // R.isKeep e = true },
        (if R.src_out (R.eEdge (Sum.inl ek)) = R.origSlot v then
          R.width_out (R.eEdge (Sum.inl ek)) x else 0) =
        if R.src ek.1 = v then R.width ek.1 x else 0 := fun ek => by
      simp only [src_out_eEdge, width_out_eEdge, srcT, widthT]
      congr 1; apply propext
      exact ⟨fun h => R.origHost.injective (congrArg Sigma.fst h), fun h => by rw [h]⟩
    simp_rw [hcongr]
    rw [← Finset.sum_subtype (Finset.univ.filter fun e => R.isKeep e = true)
      (fun _ => by simp) (fun e => if R.src e = v then R.width e x else 0)]
    rw [← Finset.sum_filter, Finset.filter_filter]
  have hS_mid : (∑ el : (Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin R.S_split × Fin R.S_split),
      if R.src_out (R.eEdge (Sum.inr (Sum.inl el))) = R.origSlot v then
        R.width_out (R.eEdge (Sum.inr (Sum.inl el))) x else 0) = 0 :=
    Finset.sum_eq_zero fun el _ => by
      simp only [src_out_eEdge, srcT, (R.origSlot_ne_relaySlot _ _ _ _).symm, ↓reduceIte]
  have hS_inr : (∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), ∑ s' : Fin R.S_split,
      if R.src_out (R.eEdge (Sum.inr (Sum.inr ⟨u, i, s'⟩))) = R.origSlot v then
        R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨u, i, s'⟩))) x else 0) = 0 :=
    Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s' _ => by
      simp only [src_out_eEdge, srcT, (R.origSlot_ne_relaySlot _ _ _ _).symm, ↓reduceIte]
  have hD_inl : (∑ ek : { e : Fin R.E // R.isKeep e = true },
      if R.dst_out (R.eEdge (Sum.inl ek)) = R.origSlot v then
        R.width_out (R.eEdge (Sum.inl ek)) (xorVec x (R.shift_out (R.eEdge (Sum.inl ek)))) else 0) =
      ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.dst e = v),
        R.width e (xorVec x (R.shift e)) := by
    have hcongr : ∀ ek : { e : Fin R.E // R.isKeep e = true },
        (if R.dst_out (R.eEdge (Sum.inl ek)) = R.origSlot v then
          R.width_out (R.eEdge (Sum.inl ek)) (xorVec x (R.shift_out (R.eEdge (Sum.inl ek)))) else 0) =
        if R.dst ek.1 = v then R.width ek.1 (xorVec x (R.shift ek.1)) else 0 := fun ek => by
      simp only [dst_out_eEdge, width_out_eEdge, shift_out_eEdge, dstT, widthT, shiftT]
      congr 1; apply propext
      exact ⟨fun h => R.origHost.injective (congrArg Sigma.fst h), fun h => by rw [h]⟩
    simp_rw [hcongr]
    rw [← Finset.sum_subtype (Finset.univ.filter fun e => R.isKeep e = true)
      (fun _ => by simp) (fun e => if R.dst e = v then R.width e (xorVec x (R.shift e)) else 0)]
    rw [← Finset.sum_filter, Finset.filter_filter]
  have hD_mid : (∑ el : (Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin R.S_split × Fin R.S_split),
      if R.dst_out (R.eEdge (Sum.inr (Sum.inl el))) = R.origSlot v then
        R.width_out (R.eEdge (Sum.inr (Sum.inl el)))
          (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inl el))))) else 0) = 0 :=
    Finset.sum_eq_zero fun el _ => by
      simp only [dst_out_eEdge, dstT, (R.origSlot_ne_relaySlot _ _ _ _).symm, ↓reduceIte]
  have hD_inr : (∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), ∑ s' : Fin R.S_split,
      if R.dst_out (R.eEdge (Sum.inr (Sum.inr ⟨u, i, s'⟩))) = R.origSlot v then
        R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨u, i, s'⟩)))
          (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨u, i, s'⟩))))) else 0) =
      R.relWidth v x := by
    have hcongr : ∀ (u : Fin R.H) (i : Fin (R.treeSz u)) (s' : Fin R.S_split),
        (if R.dst_out (R.eEdge (Sum.inr (Sum.inr ⟨u, i, s'⟩))) = R.origSlot v then
          R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨u, i, s'⟩)))
            (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨u, i, s'⟩))))) else 0) =
        if u = v ∧ i.1 = 0 then R.nodeSliceW u i s' x else 0 := fun u i s' => by
      simp only [dst_out_eEdge, width_out_eEdge, shift_out_eEdge, dstT, widthT, shiftT, xorVec_zero]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceDIte, and_true]
        by_cases huv : u = v
        · simp only [huv, ↓reduceIte]
        · rw [if_neg (fun h => huv (R.origHost.injective (congrArg Sigma.fst h))), if_neg huv]
      · simp only [hi0, ↓reduceDIte, and_false, ↓reduceIte, (R.origSlot_ne_relaySlot _ _ _ _).symm]
    simp_rw [hcongr]
    rw [Finset.sum_eq_single v]
    · by_cases hd0 : R.dRel v = 0
      · have hts0 : R.treeSz v = 0 := by dsimp only [treeSz]; rw [if_pos hd0]
        have hLHS : (∑ i : Fin (R.treeSz v), ∑ s' : Fin R.S_split,
            if v = v ∧ i.1 = 0 then R.nodeSliceW v i s' x else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => False.elim (by have := i.2; omega)
        have hRHS : R.relWidth v x = 0 := by
          rw [← R.sum_leafW v x]
          exact Finset.sum_eq_zero fun p _ => False.elim (by have := p.2; omega)
        rw [hLHS, hRHS]
      · have hdpos : 1 ≤ R.dRel v := Nat.pos_of_ne_zero hd0
        have hpos : 0 < R.treeSz v := by rw [R.treeSz_eq_of_pos hdpos]; omega
        rw [Finset.sum_eq_single (⟨0, hpos⟩ : Fin (R.treeSz v))]
        · simp only [true_and, ↓reduceIte]
          dsimp only [nodeSliceW]
          rw [sum_sliceCount _ _ R.S_split R.hS]
          dsimp only [nodeSubW]; rw [subWNode_root, R.sum_leafW]
        · intro i _ hi
          exact Finset.sum_eq_zero fun s' _ => if_neg (fun h => hi (Fin.ext h.2))
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ huv
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s' _ => if_neg (fun h => huv h.1)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hS_inl, hS_mid, hS_inr, hD_inl, hD_mid, hD_inr]; dsimp only [keepWidth]; omega

private lemma deg_out_relay (v : Fin R.H) (i : Fin (R.treeSz v)) (s : Fin R.S_split)
    (x : Fin R.μ → Bool) :
    R.deg_out (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm) x =
      2 * R.nodeSliceW v i s x := by
  have hslot : (⟨R.relayHost v i, s.cast (R.numSlots_relay v i).symm⟩ : R.Slot) = R.relaySlot v i s := rfl
  dsimp only [deg_out]; rw [hslot, Finset.sum_filter, Finset.sum_filter]
  rw [R.sum_edge_split, R.sum_edge_split]
  have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
  have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
  have hS_inl : (∑ ek : { e : Fin R.E // R.isKeep e = true },
      if R.src_out (R.eEdge (Sum.inl ek)) = R.relaySlot v i s then
        R.width_out (R.eEdge (Sum.inl ek)) x else 0) = 0 :=
    Finset.sum_eq_zero fun ek _ => by
      simp only [src_out_eEdge, srcT, R.origSlot_ne_relaySlot, ↓reduceIte]
  have hD_inl : (∑ ek : { e : Fin R.E // R.isKeep e = true },
      if R.dst_out (R.eEdge (Sum.inl ek)) = R.relaySlot v i s then
        R.width_out (R.eEdge (Sum.inl ek)) (xorVec x (R.shift_out (R.eEdge (Sum.inl ek)))) else 0) = 0 :=
    Finset.sum_eq_zero fun ek _ => by
      simp only [dst_out_eEdge, dstT, R.origSlot_ne_relaySlot, ↓reduceIte]
  have hS_inr : (∑ u : Fin R.H, ∑ j : Fin (R.treeSz u), ∑ s' : Fin R.S_split,
      if R.src_out (R.eEdge (Sum.inr (Sum.inr ⟨u, j, s'⟩))) = R.relaySlot v i s then
        R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨u, j, s'⟩))) x else 0) =
      R.nodeSliceW v i s x := by
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single s]
        · simp only [src_out_eEdge, width_out_eEdge, srcT, widthT, ↓reduceIte]
        · intro s' _ hs'
          simp only [src_out_eEdge, srcT]
          rw [if_neg (fun h => hs' (R.relaySlot_inj h).2.2)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj
        exact Finset.sum_eq_zero fun s' _ => by
          simp only [src_out_eEdge, srcT]
          rw [if_neg (fun h => hj (eq_of_heq (R.relaySlot_inj h).2.1))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s' _ => by
        simp only [src_out_eEdge, srcT]
        rw [if_neg (fun h => hu (R.relaySlot_inj h).1)]
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases hint : i.1 + 1 < R.dRel v
  · have hS_mid : (∑ el : (Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin R.S_split × Fin R.S_split),
        if R.src_out (R.eEdge (Sum.inr (Sum.inl el))) = R.relaySlot v i s then
          R.width_out (R.eEdge (Sum.inr (Sum.inl el))) x else 0) = 0 :=
      Finset.sum_eq_zero fun ⟨e, hnk, s₁, s₂⟩ _ => by
        simp only [src_out_eEdge, srcT]
        rw [if_neg (fun h => by
          obtain ⟨hv, hi, _⟩ := R.relaySlot_inj h; subst hv
          have := congrArg Fin.val (eq_of_heq hi); dsimp only [srcLeaf, leafIdx] at this; omega)]
    have hD_mid : (∑ el : (Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin R.S_split × Fin R.S_split),
        if R.dst_out (R.eEdge (Sum.inr (Sum.inl el))) = R.relaySlot v i s then
          R.width_out (R.eEdge (Sum.inr (Sum.inl el)))
            (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inl el))))) else 0) = 0 :=
      Finset.sum_eq_zero fun ⟨e, hnk, s₁, s₂⟩ _ => by
        simp only [dst_out_eEdge, dstT]
        rw [if_neg (fun h => by
          obtain ⟨hv, hi, _⟩ := R.relaySlot_inj h; subst hv
          have := congrArg Fin.val (eq_of_heq hi); dsimp only [dstLeaf, leafIdx] at this; omega)]
    let iL : Fin (R.treeSz v) := ⟨2 * (i.1 + 1) - 1, by omega⟩
    let iR : Fin (R.treeSz v) := ⟨2 * (i.1 + 1), by omega⟩
    have hD_inr : (∑ u : Fin R.H, ∑ j : Fin (R.treeSz u), ∑ s' : Fin R.S_split,
        if R.dst_out (R.eEdge (Sum.inr (Sum.inr ⟨u, j, s'⟩))) = R.relaySlot v i s then
          R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨u, j, s'⟩)))
            (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨u, j, s'⟩))))) else 0) =
        R.nodeSliceW v iL s x + R.nodeSliceW v iR s x := by
      rw [Finset.sum_eq_single v]
      · have hinner : ∀ j : Fin (R.treeSz v),
            (∑ s' : Fin R.S_split,
              if R.dst_out (R.eEdge (Sum.inr (Sum.inr ⟨v, j, s'⟩))) = R.relaySlot v i s then
                R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨v, j, s'⟩)))
                  (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨v, j, s'⟩))))) else 0) =
            if j = iL ∨ j = iR then R.nodeSliceW v j s x else 0 := fun j => by
          by_cases hj : j = iL ∨ j = iR
          · rw [if_pos hj, Finset.sum_eq_single s]
            · simp only [dst_out_eEdge, width_out_eEdge, shift_out_eEdge, dstT, widthT, shiftT, xorVec_zero]
              have hj0 : j.1 ≠ 0 := by rcases hj with rfl | rfl <;> dsimp [iL, iR] <;> omega
              simp only [hj0, ↓reduceDIte]
              have hpar : (⟨(j.1 + 1) / 2 - 1, by have := j.2; omega⟩ : Fin (R.treeSz v)) = i := by
                ext; rcases hj with rfl | rfl <;> dsimp [iL, iR] <;> omega
              simp only [hpar, ↓reduceIte]
            · intro s' _ hs'
              simp only [dst_out_eEdge, dstT]
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceDIte, R.origSlot_ne_relaySlot, ↓reduceIte]
              · simp only [hj0, ↓reduceDIte]
                rw [if_neg (fun h => hs' (R.relaySlot_inj h).2.2)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hj]
            exact Finset.sum_eq_zero fun s' _ => by
              simp only [dst_out_eEdge, dstT]
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceDIte, R.origSlot_ne_relaySlot, ↓reduceIte]
              · simp only [hj0, ↓reduceDIte]
                rw [if_neg (fun h => by
                  have hpar := eq_of_heq (R.relaySlot_inj h).2.1
                  have hval := congrArg Fin.val hpar; dsimp only at hval
                  apply hj
                  by_cases hpar2 : j.1 = 2 * (i.1 + 1) - 1
                  · exact Or.inl (Fin.ext hpar2)
                  · exact Or.inr (Fin.ext (by dsimp only [iR]; omega)))]
        simp_rw [hinner]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun j : Fin (R.treeSz v) => j = iL ∨ j = iR) = {iL, iR} := by
          ext j; simp
        rw [hfilt, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp [iL, iR] at this; omega)]
      · intro u _ hu
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s' _ => by
          simp only [dst_out_eEdge, dstT]
          by_cases hj0 : j.1 = 0
          · simp only [hj0, ↓reduceDIte, R.origSlot_ne_relaySlot, ↓reduceIte]
          · simp only [hj0, ↓reduceDIte]
            rw [if_neg (fun h => hu (R.relaySlot_inj h).1)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsplit : R.nodeSliceW v i s x = R.nodeSliceW v iL s x + R.nodeSliceW v iR s x := by
      dsimp only [nodeSliceW, nodeOff, nodeSubW]
      have h1 := sliceCount_subWNode_split (R.dRel v) hd (R.leafW v x) R.S_split s (i.1 + 1) (by omega) hint
      have hL : iL.1 + 1 = 2 * (i.1 + 1) := by dsimp [iL]; omega
      have hR : iR.1 + 1 = 2 * (i.1 + 1) + 1 := rfl
      have hgen : ∀ (k₁ k₂ : ℕ) (h1a : 1 ≤ k₁) (h1b : k₁ < 2 * R.dRel v)
          (h2a : 1 ≤ k₂) (h2b : k₂ < 2 * R.dRel v) (heq : k₁ = k₂),
          sliceCount (offNode (R.dRel v) hd (R.leafW v x) k₁ h1a h1b)
            (subWNode (R.dRel v) hd (R.leafW v x) k₁ h1a h1b) R.S_split s =
          sliceCount (offNode (R.dRel v) hd (R.leafW v x) k₂ h2a h2b)
            (subWNode (R.dRel v) hd (R.leafW v x) k₂ h2a h2b) R.S_split s := by
        intro k₁ k₂ _ _ _ _ heq; subst heq; rfl
      rw [h1,
          hgen (2 * (i.1 + 1)) (iL.1 + 1) (by omega) (by omega) (by omega) (by omega) hL.symm,
          hgen (2 * (i.1 + 1) + 1) (iR.1 + 1) (by omega) (by omega) (by omega) (by omega) hR.symm]
    rw [hS_inl, hS_mid, hS_inr, hD_inl, hD_mid, hD_inr]; omega
  · have hD_inr : (∑ u : Fin R.H, ∑ j : Fin (R.treeSz u), ∑ s' : Fin R.S_split,
        if R.dst_out (R.eEdge (Sum.inr (Sum.inr ⟨u, j, s'⟩))) = R.relaySlot v i s then
          R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨u, j, s'⟩)))
            (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨u, j, s'⟩))))) else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s' _ => by
        simp only [dst_out_eEdge, dstT]
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceDIte, R.origSlot_ne_relaySlot, ↓reduceIte]
        · simp only [hj0, ↓reduceDIte]
          rw [if_neg (fun h => by
            obtain ⟨rfl, hj, _⟩ := R.relaySlot_inj h
            have hval := congrArg Fin.val (eq_of_heq hj); dsimp only at hval
            have := j.2; omega)]
    let p : Fin (R.dRel v) := ⟨i.1 + 1 - R.dRel v, by omega⟩
    have hi_eq : i = R.leafIdx v p := by ext; dsimp [leafIdx, p]; omega
    have hleafRP : ∀ {u₁ u₂ : Fin R.H} (hu : u₁ = u₂) (a : R.RP u₁) (b : R.RP u₂),
        HEq (R.leafIdx u₁ (R.eRP u₁ a)) (R.leafIdx u₂ (R.eRP u₂ b)) → HEq a b := by
      intro u₁ u₂ hu a b h; subst hu
      have hval := congrArg Fin.val (eq_of_heq h); dsimp only [leafIdx] at hval
      exact heq_of_eq ((R.eRP u₁).injective (Fin.ext (by omega)))
    have hinl_eq : ∀ {e₁ e₂ : Fin R.E} (hnk₁ : R.isKeep e₁ = false) (hnk₂ : R.isKeep e₂ = false),
        R.src e₁ = R.src e₂ → HEq (R.srcLeaf e₁ hnk₁) (R.srcLeaf e₂ hnk₂) → e₁ = e₂ := by
      intro e₁ e₂ hnk₁ hnk₂ hv hl
      have hheq := hleafRP hv (Sum.inl ⟨e₁, hnk₁, rfl⟩) (Sum.inl ⟨e₂, hnk₂, rfl⟩) hl
      have hgen : ∀ {u₁ u₂ : Fin R.H} (hu : u₁ = u₂)
          (x₁ : Σ' (e : Fin R.E) (_ : R.isKeep e = false), R.src e = u₁)
          (x₂ : Σ' (e : Fin R.E) (_ : R.isKeep e = false), R.src e = u₂),
          HEq (Sum.inl x₁ : R.RP u₁) (Sum.inl x₂ : R.RP u₂) → x₁.1 = x₂.1 := by
        intro u₁ u₂ hu x₁ x₂ hh; subst hu; have := Sum.inl.inj (eq_of_heq hh); exact congrArg PSigma.fst this
      exact hgen hv ⟨e₁, hnk₁, rfl⟩ ⟨e₂, hnk₂, rfl⟩ hheq
    have hinr_eq : ∀ {e₁ e₂ : Fin R.E} (hnk₁ : R.isKeep e₁ = false) (hnk₂ : R.isKeep e₂ = false),
        R.dst e₁ = R.dst e₂ → HEq (R.dstLeaf e₁ hnk₁) (R.dstLeaf e₂ hnk₂) → e₁ = e₂ := by
      intro e₁ e₂ hnk₁ hnk₂ hv hl
      have hheq := hleafRP hv (Sum.inr ⟨e₁, hnk₁, rfl⟩) (Sum.inr ⟨e₂, hnk₂, rfl⟩) hl
      have hgen : ∀ {u₁ u₂ : Fin R.H} (hu : u₁ = u₂)
          (x₁ : Σ' (e : Fin R.E) (_ : R.isKeep e = false), R.dst e = u₁)
          (x₂ : Σ' (e : Fin R.E) (_ : R.isKeep e = false), R.dst e = u₂),
          HEq (Sum.inr x₁ : R.RP u₁) (Sum.inr x₂ : R.RP u₂) → x₁.1 = x₂.1 := by
        intro u₁ u₂ hu x₁ x₂ hh; subst hu; have := Sum.inr.inj (eq_of_heq hh); exact congrArg PSigma.fst this
      exact hgen hv ⟨e₁, hnk₁, rfl⟩ ⟨e₂, hnk₂, rfl⟩ hheq
    have hinl_ne_inr : ∀ {e₁ e₂ : Fin R.E} (hnk₁ : R.isKeep e₁ = false) (hnk₂ : R.isKeep e₂ = false),
        R.src e₁ = R.dst e₂ → HEq (R.srcLeaf e₁ hnk₁) (R.dstLeaf e₂ hnk₂) → False := by
      intro e₁ e₂ hnk₁ hnk₂ hv hl
      have hheq := hleafRP hv (Sum.inl ⟨e₁, hnk₁, rfl⟩) (Sum.inr ⟨e₂, hnk₂, rfl⟩) hl
      have hgen : ∀ {u₁ u₂ : Fin R.H} (hu : u₁ = u₂) (a : _) (b : _),
          HEq (Sum.inl a : R.RP u₁) (Sum.inr b : R.RP u₂) → False := by
        intro u₁ u₂ hu a b hh; subst hu; cases eq_of_heq hh
      exact hgen hv _ _ hheq
    cases hrp : (R.eRP v).symm p with
    | inl es =>
      rcases es with ⟨e₀, hnk₀, hs₀⟩
      subst hs₀
      have hsrcL : i = R.srcLeaf e₀ hnk₀ := by
        rw [hi_eq]; dsimp only [srcLeaf]; congr 1
        exact (R.eRP (R.src e₀)).symm.injective (hrp.trans ((R.eRP _).symm_apply_apply _).symm)
      have hS_mid : (∑ el : (Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin R.S_split × Fin R.S_split),
          if R.src_out (R.eEdge (Sum.inr (Sum.inl el))) = R.relaySlot (R.src e₀) i s then
            R.width_out (R.eEdge (Sum.inr (Sum.inl el))) x else 0) =
          R.nodeSliceW (R.src e₀) i s x := by
        rw [Finset.sum_eq_single (⟨e₀, hnk₀, s, R.leafDelta e₀ hnk₀ x s⟩ :
            Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin R.S_split × Fin R.S_split)]
        · simp only [src_out_eEdge, width_out_eEdge, srcT, widthT, hsrcL, ↓reduceIte]
        · rintro ⟨e, hnk, s₁, s₂⟩ _ hne
          simp only [src_out_eEdge, width_out_eEdge, srcT, widthT]
          by_cases hslotEq : R.relaySlot (R.src e) (R.srcLeaf e hnk) s₁ = R.relaySlot (R.src e₀) i s
          · rw [if_pos hslotEq]
            obtain ⟨hv, hleaf, hs1⟩ := R.relaySlot_inj hslotEq
            have he_eq : e = e₀ := hinl_eq hnk hnk₀ hv (by rw [← hsrcL]; exact hleaf)
            subst he_eq; subst hs1
            have hs2 : s₂ ≠ R.leafDelta e hnk x s₁ := fun h => hne (by subst h; rfl)
            rw [if_neg hs2]
          · rw [if_neg hslotEq]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hD_mid : (∑ el : (Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin R.S_split × Fin R.S_split),
          if R.dst_out (R.eEdge (Sum.inr (Sum.inl el))) = R.relaySlot (R.src e₀) i s then
            R.width_out (R.eEdge (Sum.inr (Sum.inl el)))
              (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inl el))))) else 0) = 0 :=
        Finset.sum_eq_zero fun ⟨e, hnk, s₁, s₂⟩ _ => by
          simp only [dst_out_eEdge, dstT]
          rw [if_neg (fun h => by
            obtain ⟨hv, hleaf, _⟩ := R.relaySlot_inj h
            exact hinl_ne_inr hnk₀ hnk hv.symm (by rw [← hsrcL]; exact hleaf.symm))]
      rw [hS_inl, hS_mid, hS_inr, hD_inl, hD_mid, hD_inr]; omega
    | inr ed =>
      rcases ed with ⟨e₀, hnk₀, hd₀⟩
      subst hd₀
      have hdstL : i = R.dstLeaf e₀ hnk₀ := by
        rw [hi_eq]; dsimp only [dstLeaf]; congr 1
        exact (R.eRP (R.dst e₀)).symm.injective (hrp.trans ((R.eRP _).symm_apply_apply _).symm)
      have hS_mid : (∑ el : (Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin R.S_split × Fin R.S_split),
          if R.src_out (R.eEdge (Sum.inr (Sum.inl el))) = R.relaySlot (R.dst e₀) i s then
            R.width_out (R.eEdge (Sum.inr (Sum.inl el))) x else 0) = 0 :=
        Finset.sum_eq_zero fun ⟨e, hnk, s₁, s₂⟩ _ => by
          simp only [src_out_eEdge, srcT]
          rw [if_neg (fun h => by
            obtain ⟨hv, hleaf, _⟩ := R.relaySlot_inj h
            exact hinl_ne_inr hnk hnk₀ hv (by rw [← hdstL]; exact hleaf))]
      let s₁₀ : Fin R.S_split :=
        sliceShift (R.nodeOff (R.dst e₀) (R.dstLeaf e₀ hnk₀) x)
          (R.nodeOff (R.src e₀) (R.srcLeaf e₀ hnk₀) (xorVec x (R.shift e₀))) R.S_split R.hS s
      have hs10_delta : R.leafDelta e₀ hnk₀ (xorVec x (R.shift e₀)) s₁₀ = s := by
        dsimp only [leafDelta, s₁₀]; rw [xorVec_invol]
        exact sliceShift_invol _ _ R.S_split R.hS s
      have hD_mid : (∑ el : (Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin R.S_split × Fin R.S_split),
          if R.dst_out (R.eEdge (Sum.inr (Sum.inl el))) = R.relaySlot (R.dst e₀) i s then
            R.width_out (R.eEdge (Sum.inr (Sum.inl el)))
              (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inl el))))) else 0) =
          R.nodeSliceW (R.dst e₀) i s x := by
        rw [Finset.sum_eq_single (⟨e₀, hnk₀, s₁₀, s⟩ :
            Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin R.S_split × Fin R.S_split)]
        · simp only [dst_out_eEdge, width_out_eEdge, shift_out_eEdge, dstT, widthT, shiftT,
            hdstL, hs10_delta, ↓reduceIte]
          have h := R.nodeSliceW_leaf_eq e₀ hnk₀ (xorVec x (R.shift e₀)) s₁₀
          rw [hs10_delta, xorVec_invol] at h; exact h.symm
        · rintro ⟨e, hnk, s₁, s₂⟩ _ hne
          simp only [dst_out_eEdge, width_out_eEdge, shift_out_eEdge, dstT, widthT, shiftT]
          by_cases hslotEq : R.relaySlot (R.dst e) (R.dstLeaf e hnk) s₂ = R.relaySlot (R.dst e₀) i s
          · rw [if_pos hslotEq]
            obtain ⟨hv, hleaf, hs2⟩ := R.relaySlot_inj hslotEq
            have he_eq : e = e₀ := hinr_eq hnk hnk₀ hv (by rw [← hdstL]; exact hleaf)
            subst he_eq; subst hs2
            have hs1 : s₂ ≠ R.leafDelta e hnk (xorVec x (R.shift e)) s₁ := by
              intro heq; apply hne
              have hs1_eq : s₁ = s₁₀ := by
                have := congrArg (sliceShift (R.nodeOff (R.dst e) (R.dstLeaf e hnk) x)
                  (R.nodeOff (R.src e) (R.srcLeaf e hnk) (xorVec x (R.shift e))) R.S_split R.hS) heq
                dsimp only [leafDelta, s₁₀] at this ⊢
                rw [xorVec_invol, sliceShift_invol] at this; exact this.symm
              subst hs1_eq; rfl
            rw [if_neg hs1]
          · rw [if_neg hslotEq]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hS_inl, hS_mid, hS_inr, hD_inl, hD_mid, hD_inr]; omega

private lemma host_sum_split (f : ∀ h : Fin R.H_out, Fin (R.numSlots h) → ℕ) :
    (∑ h : Fin R.H_out, ∑ s : Fin (R.numSlots h), f h s) =
      (∑ v : Fin R.H, f (R.origHost v) ⟨0, by rw [R.numSlots_orig v]; omega⟩) +
      (∑ v : Fin R.H, ∑ i : Fin (R.treeSz v), ∑ s : Fin R.S_split,
        f (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm)) := by
  rw [← Fintype.sum_equiv R.eHost (fun t => ∑ s : Fin (R.numSlots (R.eHost t)), f (R.eHost t) s)
    (fun h => ∑ s : Fin (R.numSlots h), f h s) (fun _ => rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    change (∑ s : Fin (R.numSlots (R.origHost v)), f (R.origHost v) s) = _
    rw [Finset.sum_eq_single ⟨0, by rw [R.numSlots_orig v]; omega⟩]
    · intro s _ hs; exfalso; apply hs; ext; have := s.2; have := R.numSlots_orig v; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
    exact (Fintype.sum_equiv (finCongr (R.numSlots_relay v i).symm)
      (fun s : Fin R.S_split => f (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm))
      (fun s : Fin (R.numSlots (R.relayHost v i)) => f (R.relayHost v i) s)
      (fun _ => rfl)).symm

private lemma host_sum_bound (h : Fin R.H_out) (x : Fin R.μ → Bool) :
    (∑ s : Fin (R.numSlots h), R.deg_out h s x) ≤
      if h ∈ Set.range R.origHost then R.keepWidth (R.relayRoot h) x + R.relWidth (R.relayRoot h) x
      else 2 * R.relWidth (R.relayRoot h) x := by
  have hgen : ∀ (t : R.HostT),
      (∑ s : Fin (R.numSlots (R.eHost t)), R.deg_out (R.eHost t) s x) ≤
        if R.eHost t ∈ Set.range R.origHost then
          R.keepWidth (R.relayRoot (R.eHost t)) x + R.relWidth (R.relayRoot (R.eHost t)) x
        else 2 * R.relWidth (R.relayRoot (R.eHost t)) x := by
    rintro (v | ⟨v, i⟩)
    · have hmem : R.eHost (Sum.inl v) ∈ Set.range R.origHost := ⟨v, rfl⟩
      rw [if_pos hmem]
      change (∑ s : Fin (R.numSlots (R.origHost v)), R.deg_out (R.origHost v) s x) ≤ _
      have hroot : R.relayRoot (R.eHost (Sum.inl v)) = v := by
        dsimp only [relayRoot]; rw [R.eHost.symm_apply_apply]
      rw [hroot, Finset.sum_eq_single ⟨0, by rw [R.numSlots_orig v]; omega⟩]
      · rw [R.deg_out_orig]
      · intro s _ hs; exfalso; apply hs; ext; have := s.2; have := R.numSlots_orig v; omega
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · have hnot : R.eHost (Sum.inr ⟨v, i⟩) ∉ Set.range R.origHost := by
        rintro ⟨u, hu⟩; rw [origHost_apply] at hu; have := R.eHost.injective hu; cases this
      rw [if_neg hnot]
      have hroot : R.relayRoot (R.eHost (Sum.inr ⟨v, i⟩)) = v := by
        dsimp only [relayRoot]; rw [R.eHost.symm_apply_apply]
      rw [hroot]
      change (∑ s : Fin (R.numSlots (R.relayHost v i)), R.deg_out (R.relayHost v i) s x) ≤ _
      rw [← Fintype.sum_equiv (finCongr (R.numSlots_relay v i).symm)
        (fun s : Fin R.S_split => R.deg_out (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm) x)
        (fun s => R.deg_out (R.relayHost v i) s x) (fun _ => rfl)]
      simp_rw [R.deg_out_relay v i _ x, ← Finset.mul_sum]
      dsimp only [nodeSliceW]; rw [sum_sliceCount _ _ R.S_split R.hS]
      exact Nat.mul_le_mul_left 2 (by
        dsimp only [nodeSubW]; rw [← R.sum_leafW v x]; exact subWNode_le_root _ _ _ _ _ _)
  have hcast : R.eHost (R.eHost.symm h) = h := R.eHost.apply_symm_apply h
  have hres := hgen (R.eHost.symm h)
  generalize R.eHost (R.eHost.symm h) = h' at hcast hres; subst hcast; exact hres

private lemma min_width_bound (u_min : ℕ)
    (hmin : ∀ e x, R.width e x = 0 ∨ u_min ≤ R.width e x)
    (h : Fin R.H_out) (s : Fin (R.numSlots h)) (x : Fin R.μ → Bool)
    (hnot : h ∉ Set.range R.origHost) :
    R.deg_out h s x = 0 ∨ 2 * (u_min / R.S_split) ≤ R.deg_out h s x := by
  have hgen : ∀ (t : R.HostT) (ht : R.eHost t ∉ Set.range R.origHost)
      (s' : Fin (R.numSlots (R.eHost t))),
      R.deg_out (R.eHost t) s' x = 0 ∨ 2 * (u_min / R.S_split) ≤ R.deg_out (R.eHost t) s' x := by
    intro t ht s'
    rcases t with v | ⟨v, i⟩
    · exact False.elim (ht ⟨v, rfl⟩)
    · let s0 : Fin R.S_split := s'.cast (R.numSlots_relay v i)
      have hs' : s' = s0.cast (R.numSlots_relay v i).symm := by ext; rfl
      change R.deg_out (R.relayHost v i) s' x = 0 ∨
        2 * (u_min / R.S_split) ≤ R.deg_out (R.relayHost v i) s' x
      rw [hs', R.deg_out_relay v i s0 x]
      by_cases hw0 : R.nodeSubW v i x = 0
      · left; dsimp only [nodeSliceW, sliceCount]; rw [hw0]
        have : (Finset.univ.filter fun t : Fin 0 => (R.nodeOff v i x + t.1) % R.S_split = s0.1).card = 0 := by
          simp
        omega
      · right
        have hge : u_min ≤ R.nodeSubW v i x := by
          dsimp only [nodeSubW] at hw0 ⊢
          rw [subWNode_eq_filter_sum] at hw0 ⊢
          have hex : ∃ p ∈ Finset.univ.filter (fun p : Fin (R.dRel v) =>
                ∃ t : ℕ, (R.dRel v + p.1) / 2 ^ t = i.1 + 1), 0 < R.leafW v x p := by
            by_contra hall; push Not at hall
            apply hw0; exact Finset.sum_eq_zero fun p hp => Nat.eq_zero_of_le_zero (hall p hp)
          rcases hex with ⟨p, hp, hpos⟩
          have hple : u_min ≤ R.leafW v x p := by
            dsimp only [leafW] at hpos ⊢
            cases hrv : (R.eRP v).symm p with
            | inl es =>
              rw [hrv] at hpos; dsimp only at hpos ⊢
              exact (hmin es.1 x).resolve_left (by omega)
            | inr ed =>
              rw [hrv] at hpos; dsimp only at hpos ⊢
              exact (hmin ed.1 (xorVec x (R.shift ed.1))).resolve_left (by omega)
          exact hple.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)
        have hsl : u_min / R.S_split ≤ R.nodeSliceW v i s0 x :=
          (Nat.div_le_div_right hge).trans (sliceCount_bounds _ _ R.S_split R.hS s0).1
        omega
  have hcast : h = R.eHost (R.eHost.symm h) := (R.eHost.apply_symm_apply h).symm
  have hres := hgen (R.eHost.symm h) (by simpa only [Equiv.apply_symm_apply] using hnot)
    (s.cast (congrArg R.numSlots hcast))
  have hdeg_eq : R.deg_out (R.eHost (R.eHost.symm h)) (s.cast (congrArg R.numSlots hcast)) x =
      R.deg_out h s x := by
    generalize R.eHost (R.eHost.symm h) = h' at hcast ⊢; subst hcast; rfl
  rw [hdeg_eq] at hres; exact hres

private lemma sum_relWidth_eq :
    (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, R.relWidth v x) =
      2 * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false),
        ∑ x : Fin R.μ → Bool, R.width e x) := by
  dsimp only [relWidth]
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool,
      ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false ∧ R.src e = v), R.width e x) =
      ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false), ∑ x : Fin R.μ → Bool, R.width e x := by
    calc _ = ∑ v : Fin R.H, ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false ∧ R.src e = v),
              ∑ x : Fin R.μ → Bool, R.width e x :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v : Fin R.H, ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false),
            if R.src e = v then ∑ x : Fin R.μ → Bool, R.width e x else 0 :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter, Finset.filter_filter]
      _ = ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false),
            ∑ v : Fin R.H, if R.src e = v then ∑ x : Fin R.μ → Bool, R.width e x else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ => by rw [Finset.sum_ite_eq]; simp
  have h2 : (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool,
      ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false ∧ R.dst e = v),
        R.width e (xorVec x (R.shift e))) =
      ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false), ∑ x : Fin R.μ → Bool, R.width e x := by
    have hshift : ∀ e : Fin R.E,
        (∑ x : Fin R.μ → Bool, R.width e (xorVec x (R.shift e))) =
        ∑ x : Fin R.μ → Bool, R.width e x := fun e =>
      Fintype.sum_equiv
        { toFun := fun x => xorVec x (R.shift e), invFun := fun x => xorVec x (R.shift e)
          left_inv := fun x => xorVec_invol x (R.shift e)
          right_inv := fun x => xorVec_invol x (R.shift e) }
        _ _ (fun _ => rfl)
    calc _ = ∑ v : Fin R.H, ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false ∧ R.dst e = v),
              ∑ x : Fin R.μ → Bool, R.width e (xorVec x (R.shift e)) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v : Fin R.H, ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false ∧ R.dst e = v),
            ∑ x : Fin R.μ → Bool, R.width e x :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => hshift e
      _ = ∑ v : Fin R.H, ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false),
            if R.dst e = v then ∑ x : Fin R.μ → Bool, R.width e x else 0 :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter, Finset.filter_filter]
      _ = ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false),
            ∑ v : Fin R.H, if R.dst e = v then ∑ x : Fin R.μ → Bool, R.width e x else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ => by rw [Finset.sum_ite_eq]; simp
  rw [h1, h2]; omega

private lemma sum_keepWidth_eq :
    (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, R.keepWidth v x) =
      2 * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true),
        ∑ x : Fin R.μ → Bool, R.width e x) := by
  dsimp only [keepWidth]
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool,
      ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.src e = v), R.width e x) =
      ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true), ∑ x : Fin R.μ → Bool, R.width e x := by
    calc _ = ∑ v : Fin R.H, ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.src e = v),
              ∑ x : Fin R.μ → Bool, R.width e x :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v : Fin R.H, ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true),
            if R.src e = v then ∑ x : Fin R.μ → Bool, R.width e x else 0 :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter, Finset.filter_filter]
      _ = ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true),
            ∑ v : Fin R.H, if R.src e = v then ∑ x : Fin R.μ → Bool, R.width e x else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ => by rw [Finset.sum_ite_eq]; simp
  have h2 : (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool,
      ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.dst e = v),
        R.width e (xorVec x (R.shift e))) =
      ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true), ∑ x : Fin R.μ → Bool, R.width e x := by
    have hshift : ∀ e : Fin R.E,
        (∑ x : Fin R.μ → Bool, R.width e (xorVec x (R.shift e))) =
        ∑ x : Fin R.μ → Bool, R.width e x := fun e =>
      Fintype.sum_equiv
        { toFun := fun x => xorVec x (R.shift e), invFun := fun x => xorVec x (R.shift e)
          left_inv := fun x => xorVec_invol x (R.shift e)
          right_inv := fun x => xorVec_invol x (R.shift e) }
        _ _ (fun _ => rfl)
    calc _ = ∑ v : Fin R.H, ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.dst e = v),
              ∑ x : Fin R.μ → Bool, R.width e (xorVec x (R.shift e)) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v : Fin R.H, ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.dst e = v),
            ∑ x : Fin R.μ → Bool, R.width e x :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => hshift e
      _ = ∑ v : Fin R.H, ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true),
            if R.dst e = v then ∑ x : Fin R.μ → Bool, R.width e x else 0 :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter, Finset.filter_filter]
      _ = ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true),
            ∑ v : Fin R.H, if R.dst e = v then ∑ x : Fin R.μ → Bool, R.width e x else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ => by rw [Finset.sum_ite_eq]; simp
  rw [h1, h2]; omega

private lemma sum_nodeSubW_le (v : Fin R.H) (x : Fin R.μ → Bool) :
    (∑ i : Fin (R.treeSz v), R.nodeSubW v i x) ≤ R.L_t * R.relWidth v x := by
  by_cases hd0 : R.dRel v = 0
  · have hts0 : R.treeSz v = 0 := by dsimp only [treeSz]; rw [if_pos hd0]
    have : (∑ i : Fin (R.treeSz v), R.nodeSubW v i x) = 0 :=
      Finset.sum_eq_zero fun i _ => False.elim (by have := i.2; omega)
    rw [this]; exact Nat.zero_le _
  · have hd : 1 ≤ R.dRel v := Nat.pos_of_ne_zero hd0
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    rw [Fintype.sum_equiv (finCongr htsz) (fun i => R.nodeSubW v i x)
      (fun i : Fin (2 * R.dRel v - 1) => subWNode (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) (by omega))
      (fun _ => rfl)]
    rw [← R.sum_leafW v x]
    exact sum_subWNode_le (R.dRel v) R.D_rel hd (R.dRel_le v) (R.leafW v x)

private lemma sum_nodeSubW_sq_le (v : Fin R.H) (x : Fin R.μ → Bool) :
    (∑ i : Fin (R.treeSz v), (R.nodeSubW v i x) ^ 2) ≤ R.L_t * (R.relWidth v x) ^ 2 := by
  by_cases hd0 : R.dRel v = 0
  · have hts0 : R.treeSz v = 0 := by dsimp only [treeSz]; rw [if_pos hd0]
    have : (∑ i : Fin (R.treeSz v), (R.nodeSubW v i x) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ => False.elim (by have := i.2; omega)
    rw [this]; exact Nat.zero_le _
  · have hd : 1 ≤ R.dRel v := Nat.pos_of_ne_zero hd0
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    rw [Fintype.sum_equiv (finCongr htsz) (fun i => (R.nodeSubW v i x) ^ 2)
      (fun i : Fin (2 * R.dRel v - 1) => (subWNode (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) (by omega)) ^ 2)
      (fun _ => rfl)]
    rw [← R.sum_leafW v x]
    exact sum_subWNode_sq_le (R.dRel v) R.D_rel hd (R.dRel_le v) (R.leafW v x)

private lemma deg_sum_le (extDeg : Fin R.H → (Fin R.μ → Bool) → ℕ) :
    let fullDeg (h : Fin R.H_out) (s : Fin (R.numSlots h)) (x : Fin R.μ → Bool) : ℕ :=
      (if hh : h ∈ Set.range R.origHost then extDeg (Classical.choose hh) x else 0) +
      R.deg_out h s x
    (∑ h : Fin R.H_out, ∑ s : Fin (R.numSlots h), ∑ x : Fin R.μ → Bool, fullDeg h s x) ≤
      (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, extDeg v x) +
      2 * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true),
        ∑ x : Fin R.μ → Bool, R.width e x) +
      (4 * R.L_t + 2) * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false),
        ∑ x : Fin R.μ → Bool, R.width e x) := by
  intro fullDeg
  rw [R.host_sum_split (fun h s => ∑ x : Fin R.μ → Bool, fullDeg h s x)]
  have horig : ∀ v : Fin R.H,
      (∑ x : Fin R.μ → Bool, fullDeg (R.origHost v) ⟨0, by rw [R.numSlots_orig v]; omega⟩ x) =
      ∑ x : Fin R.μ → Bool, (extDeg v x + R.keepWidth v x + R.relWidth v x) := fun v => by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [fullDeg]
    have hm : R.origHost v ∈ Set.range R.origHost := ⟨v, rfl⟩
    rw [dif_pos hm, R.origHost.injective (Classical.choose_spec hm), R.deg_out_orig]; omega
  have hrel : ∀ (v : Fin R.H) (i : Fin (R.treeSz v)) (s : Fin R.S_split),
      (∑ x : Fin R.μ → Bool, fullDeg (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm) x) =
      ∑ x : Fin R.μ → Bool, 2 * R.nodeSliceW v i s x := fun v i s => by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [fullDeg]
    have hnot : R.relayHost v i ∉ Set.range R.origHost := by
      rintro ⟨u, hu⟩; rw [origHost_apply] at hu; have := R.eHost.injective hu; cases this
    rw [dif_neg hnot, zero_add, R.deg_out_relay]
  simp_rw [horig, hrel]
  have h1 : (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, (extDeg v x + R.keepWidth v x + R.relWidth v x)) =
      (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, extDeg v x) +
      2 * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true), ∑ x : Fin R.μ → Bool, R.width e x) +
      2 * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false), ∑ x : Fin R.μ → Bool, R.width e x) := by
    simp_rw [Finset.sum_add_distrib]; rw [R.sum_keepWidth_eq, R.sum_relWidth_eq]
  have h2 : (∑ v : Fin R.H, ∑ i : Fin (R.treeSz v), ∑ s : Fin R.S_split,
      ∑ x : Fin R.μ → Bool, 2 * R.nodeSliceW v i s x) ≤
      4 * R.L_t * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false),
        ∑ x : Fin R.μ → Bool, R.width e x) := by
    have hinner : ∀ (v : Fin R.H) (i : Fin (R.treeSz v)),
        (∑ s : Fin R.S_split, ∑ x : Fin R.μ → Bool, 2 * R.nodeSliceW v i s x) =
        ∑ x : Fin R.μ → Bool, 2 * R.nodeSubW v i x := fun v i => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]; dsimp only [nodeSliceW]; rw [sum_sliceCount _ _ R.S_split R.hS]
    simp_rw [hinner]
    calc (∑ v : Fin R.H, ∑ i : Fin (R.treeSz v), ∑ x : Fin R.μ → Bool, 2 * R.nodeSubW v i x)
        = ∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, 2 * ∑ i : Fin (R.treeSz v), R.nodeSubW v i x :=
          Finset.sum_congr rfl fun v _ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, 2 * (R.L_t * R.relWidth v x) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ =>
            Nat.mul_le_mul_left 2 (R.sum_nodeSubW_le v x)
      _ = 2 * R.L_t * ∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, R.relWidth v x := by
          have hmul : ∀ v x, 2 * (R.L_t * R.relWidth v x) = (2 * R.L_t) * R.relWidth v x := fun _ _ => by ring
          simp_rw [hmul, ← Finset.mul_sum]
      _ = 4 * R.L_t * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false),
            ∑ x : Fin R.μ → Bool, R.width e x) := by rw [R.sum_relWidth_eq]; ring
  rw [h1]; nlinarith

private lemma deg_sq_sum_le (extDeg : Fin R.H → (Fin R.μ → Bool) → ℕ) :
    let fullDeg (h : Fin R.H_out) (s : Fin (R.numSlots h)) (x : Fin R.μ → Bool) : ℕ :=
      (if hh : h ∈ Set.range R.origHost then extDeg (Classical.choose hh) x else 0) +
      R.deg_out h s x
    (∑ h : Fin R.H_out, ∑ s : Fin (R.numSlots h), ∑ x : Fin R.μ → Bool, (fullDeg h s x) ^ 2) ≤
      (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool,
        (extDeg v x + R.keepWidth v x + R.relWidth v x) ^ 2) +
      (4 * R.L_t * (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, (R.relWidth v x) ^ 2)) / R.S_split +
      16 * R.L_t * (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, R.relWidth v x) +
      8 * R.S_split * R.H_out * 2 ^ R.μ := by
  intro fullDeg
  rw [R.host_sum_split (fun h s => ∑ x : Fin R.μ → Bool, (fullDeg h s x) ^ 2)]
  have horig : ∀ v : Fin R.H,
      (∑ x : Fin R.μ → Bool, (fullDeg (R.origHost v) ⟨0, by rw [R.numSlots_orig v]; omega⟩ x) ^ 2) =
      ∑ x : Fin R.μ → Bool, (extDeg v x + R.keepWidth v x + R.relWidth v x) ^ 2 := fun v => by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [fullDeg]
    have hm : R.origHost v ∈ Set.range R.origHost := ⟨v, rfl⟩
    rw [dif_pos hm, R.origHost.injective (Classical.choose_spec hm), R.deg_out_orig, Nat.add_assoc]
  have hrel : ∀ (v : Fin R.H) (i : Fin (R.treeSz v)) (s : Fin R.S_split),
      (∑ x : Fin R.μ → Bool, (fullDeg (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm) x) ^ 2) =
      ∑ x : Fin R.μ → Bool, (2 * R.nodeSliceW v i s x) ^ 2 := fun v i s => by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [fullDeg]
    have hnot : R.relayHost v i ∉ Set.range R.origHost := by
      rintro ⟨u, hu⟩; rw [origHost_apply] at hu; have := R.eHost.injective hu; cases this
    rw [dif_neg hnot, zero_add, R.deg_out_relay]
  simp_rw [horig, hrel]
  have hstep : (∑ v : Fin R.H, ∑ i : Fin (R.treeSz v), ∑ s : Fin R.S_split,
      ∑ x : Fin R.μ → Bool, (2 * R.nodeSliceW v i s x) ^ 2) ≤
      (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, ∑ i : Fin (R.treeSz v),
        (4 * (R.nodeSubW v i x) ^ 2) / R.S_split) +
      (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, ∑ i : Fin (R.treeSz v), 4 * R.nodeSubW v i x) := by
    have hswap : ∀ v : Fin R.H,
        (∑ i : Fin (R.treeSz v), ∑ s : Fin R.S_split, ∑ x : Fin R.μ → Bool, (2 * R.nodeSliceW v i s x) ^ 2) =
        ∑ x : Fin R.μ → Bool, ∑ i : Fin (R.treeSz v), ∑ s : Fin R.S_split, (2 * R.nodeSliceW v i s x) ^ 2 :=
      fun v => by
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    simp_rw [hswap, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
      sum_sliceCount_sq _ _ R.S_split R.hS
  have hdiv : (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, ∑ i : Fin (R.treeSz v),
      (4 * (R.nodeSubW v i x) ^ 2) / R.S_split) ≤
      (4 * R.L_t * (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, (R.relWidth v x) ^ 2)) / R.S_split := by
    calc _ ≤ ∑ v : Fin R.H, ∑ x : Fin R.μ → Bool,
            (∑ i : Fin (R.treeSz v), 4 * (R.nodeSubW v i x) ^ 2) / R.S_split :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ => sum_div_le_div_sum _ _ R.S_split R.hS
      _ ≤ ∑ v : Fin R.H,
            (∑ x : Fin R.μ → Bool, ∑ i : Fin (R.treeSz v), 4 * (R.nodeSubW v i x) ^ 2) / R.S_split :=
          Finset.sum_le_sum fun v _ => sum_div_le_div_sum _ _ R.S_split R.hS
      _ ≤ (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, ∑ i : Fin (R.treeSz v), 4 * (R.nodeSubW v i x) ^ 2) / R.S_split :=
          sum_div_le_div_sum _ _ R.S_split R.hS
      _ ≤ (4 * R.L_t * (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, (R.relWidth v x) ^ 2)) / R.S_split := by
          refine Nat.div_le_div_right ?_
          calc (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, ∑ i : Fin (R.treeSz v), 4 * (R.nodeSubW v i x) ^ 2)
              = 4 * ∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, ∑ i : Fin (R.treeSz v), (R.nodeSubW v i x) ^ 2 := by
                  simp_rw [← Finset.mul_sum]
            _ ≤ 4 * ∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, R.L_t * (R.relWidth v x) ^ 2 :=
                Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ =>
                  R.sum_nodeSubW_sq_le v x)
            _ = 4 * R.L_t * (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, (R.relWidth v x) ^ 2) := by
                simp_rw [← Finset.mul_sum]; ring
  have hlin : (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, ∑ i : Fin (R.treeSz v), 4 * R.nodeSubW v i x) ≤
      16 * R.L_t * (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, R.relWidth v x) := by
    calc _ = 4 * ∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, ∑ i : Fin (R.treeSz v), R.nodeSubW v i x := by
            simp_rw [← Finset.mul_sum]
      _ ≤ 4 * ∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, R.L_t * R.relWidth v x :=
          Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ =>
            R.sum_nodeSubW_le v x)
      _ = 4 * R.L_t * (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, R.relWidth v x) := by
          simp_rw [← Finset.mul_sum]; ring
      _ ≤ 16 * R.L_t * (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, R.relWidth v x) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  omega


/-! ### Part 1b: Explicit `relaySplitTab`, Port Equivalences, and Exact Evaluation Preservation -/

private lemma subWNode_congr (d : ℕ) (hd : 1 ≤ d) (w : Fin d → ℕ)
    {k₁ k₂ : ℕ} (h1a : 1 ≤ k₁) (h1b : k₁ < 2 * d) (h2a : 1 ≤ k₂) (h2b : k₂ < 2 * d)
    (heq : k₁ = k₂) :
    subWNode d hd w k₁ h1a h1b = subWNode d hd w k₂ h2a h2b := by
  subst heq; rfl

private lemma offNode_congr (d : ℕ) (hd : 1 ≤ d) (w : Fin d → ℕ)
    {k₁ k₂ : ℕ} (h1a : 1 ≤ k₁) (h1b : k₁ < 2 * d) (h2a : 1 ≤ k₂) (h2b : k₂ < 2 * d)
    (heq : k₁ = k₂) :
    offNode d hd w k₁ h1a h1b = offNode d hd w k₂ h2a h2b := by
  subst heq; rfl

private lemma dfsBitPos_congr (d : ℕ) (hd : 1 ≤ d) (w : Fin d → ℕ)
    {k₁ k₂ : ℕ} (h1a : 1 ≤ k₁) (h1b : k₁ < 2 * d) (h2a : 1 ≤ k₂) (h2b : k₂ < 2 * d)
    (heq : k₁ = k₂)
    (a : Fin (subWNode d hd w k₁ h1a h1b)) (b : Fin (subWNode d hd w k₂ h2a h2b))
    (hab : a.1 = b.1) :
    dfsBitPos d hd w k₁ h1a h1b a = dfsBitPos d hd w k₂ h2a h2b b := by
  subst heq; congr 1; exact Fin.ext hab

private lemma sliceEquiv_congr {o₁ o₂ w₁ w₂ S : ℕ} {s : Fin S}
    (ho : o₁ = o₂) (hw : w₁ = w₂)
    (a : Fin (sliceCount o₁ w₁ S s)) (b : Fin (sliceCount o₂ w₂ S s)) (hab : a.1 = b.1) :
    (sliceEquiv o₁ w₁ S s a).1.1 = (sliceEquiv o₂ w₂ S s b).1.1 := by
  subst ho; subst hw; rw [Fin.ext hab]

private lemma nodeSliceW_split (v : Fin R.H) (i : Fin (R.treeSz v)) (s : Fin R.S_split)
    (x : Fin R.μ → Bool) (hint : i.1 + 1 < R.dRel v) :
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    R.nodeSliceW v i s x =
      R.nodeSliceW v ⟨2 * (i.1 + 1) - 1, by omega⟩ s x +
      R.nodeSliceW v ⟨2 * (i.1 + 1), by omega⟩ s x := by
  intro hd htsz
  dsimp only [nodeSliceW, nodeOff, nodeSubW]
  have h1 := sliceCount_subWNode_split (R.dRel v) hd (R.leafW v x) R.S_split s (i.1 + 1) (by omega) hint
  have hL : 2 * (i.1 + 1) = 2 * (i.1 + 1) - 1 + 1 := by omega
  rw [h1, offNode_congr (R.dRel v) hd (R.leafW v x) _ _ _ _ hL,
      subWNode_congr (R.dRel v) hd (R.leafW v x) _ _ _ _ hL]

private noncomputable def relWL_node (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool) : ℕ :=
  if hint : i.1 + 1 < R.dRel v then
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    R.nodeSliceW v ⟨2 * (i.1 + 1) - 1, by omega⟩ s x
  else R.nodeSliceW v i s x

private noncomputable def relWR_node (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool) : ℕ :=
  if hint : i.1 + 1 < R.dRel v then
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    R.nodeSliceW v ⟨2 * (i.1 + 1), by omega⟩ s x
  else 0

private lemma relWL_add_relWR_node (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool) :
    R.relWL_node v i s x + R.relWR_node v i s x = R.nodeSliceW v i s x := by
  dsimp only [relWL_node, relWR_node]
  split_ifs with hint
  · exact (R.nodeSliceW_split v i s x hint).symm
  · exact Nat.add_zero _

private noncomputable def relWL_aux (t : R.HostT) (s : Fin (R.numSlots (R.eHost t)))
    (x : Fin R.μ → Bool) : ℕ :=
  match t with
  | Sum.inl _ => 0
  | Sum.inr ⟨v, i⟩ => R.relWL_node v i (s.cast (R.numSlots_relay v i)) x

private noncomputable def relWR_aux (t : R.HostT) (s : Fin (R.numSlots (R.eHost t)))
    (x : Fin R.μ → Bool) : ℕ :=
  match t with
  | Sum.inl _ => 0
  | Sum.inr ⟨v, i⟩ => R.relWR_node v i (s.cast (R.numSlots_relay v i)) x

private noncomputable def relWL (h : Fin R.H_out) (_hh : h ∉ Set.range R.origHost)
    (s : Fin (R.numSlots h)) (x : Fin R.μ → Bool) : ℕ :=
  R.relWL_aux (R.eHost.symm h) (s.cast (congrArg R.numSlots (R.eHost.apply_symm_apply h).symm)) x

private noncomputable def relWR (h : Fin R.H_out) (_hh : h ∉ Set.range R.origHost)
    (s : Fin (R.numSlots h)) (x : Fin R.μ → Bool) : ℕ :=
  R.relWR_aux (R.eHost.symm h) (s.cast (congrArg R.numSlots (R.eHost.apply_symm_apply h).symm)) x

private lemma relWL_relay (v : Fin R.H) (i : Fin (R.treeSz v)) (s : Fin R.S_split)
    (x : Fin R.μ → Bool) (hh : R.relayHost v i ∉ Set.range R.origHost) :
    R.relWL (R.relayHost v i) hh (s.cast (R.numSlots_relay v i).symm) x = R.relWL_node v i s x := by
  dsimp only [relWL]
  have hsym : R.eHost.symm (R.relayHost v i) = Sum.inr ⟨v, i⟩ := R.eHost.symm_apply_apply _
  have hgen : ∀ (t : R.HostT) (ht : t = Sum.inr ⟨v, i⟩)
      (hnum : R.numSlots (R.relayHost v i) = R.numSlots (R.eHost t)),
      R.relWL_aux t ((s.cast (R.numSlots_relay v i).symm).cast hnum) x = R.relWL_node v i s x := by
    intro t ht _; subst ht; dsimp only [relWL_aux]; congr 1
  exact hgen _ hsym _

private lemma relWR_relay (v : Fin R.H) (i : Fin (R.treeSz v)) (s : Fin R.S_split)
    (x : Fin R.μ → Bool) (hh : R.relayHost v i ∉ Set.range R.origHost) :
    R.relWR (R.relayHost v i) hh (s.cast (R.numSlots_relay v i).symm) x = R.relWR_node v i s x := by
  dsimp only [relWR]
  have hsym : R.eHost.symm (R.relayHost v i) = Sum.inr ⟨v, i⟩ := R.eHost.symm_apply_apply _
  have hgen : ∀ (t : R.HostT) (ht : t = Sum.inr ⟨v, i⟩)
      (hnum : R.numSlots (R.relayHost v i) = R.numSlots (R.eHost t)),
      R.relWR_aux t ((s.cast (R.numSlots_relay v i).symm).cast hnum) x = R.relWR_node v i s x := by
    intro t ht _; subst ht; dsimp only [relWR_aux]; congr 1
  exact hgen _ hsym _

private lemma deg_out_eq_two_mul_relWL_add_relWR (h : Fin R.H_out) (hh : h ∉ Set.range R.origHost)
    (s : Fin (R.numSlots h)) (x : Fin R.μ → Bool) :
    R.deg_out h s x = 2 * (R.relWL h hh s x + R.relWR h hh s x) := by
  have hgen : ∀ (t : R.HostT) (ht : R.eHost t ∉ Set.range R.origHost)
      (s' : Fin (R.numSlots (R.eHost t))),
      R.deg_out (R.eHost t) s' x = 2 * (R.relWL (R.eHost t) ht s' x + R.relWR (R.eHost t) ht s' x) := by
    rintro (v | ⟨v, i⟩) ht s'
    · exact False.elim (ht ⟨v, rfl⟩)
    · let s0 : Fin R.S_split := s'.cast (R.numSlots_relay v i)
      have hs' : s' = s0.cast (R.numSlots_relay v i).symm := by ext; rfl
      have ht' : R.relayHost v i ∉ Set.range R.origHost := ht
      change R.deg_out (R.relayHost v i) s' x =
        2 * (R.relWL (R.relayHost v i) ht' s' x + R.relWR (R.relayHost v i) ht' s' x)
      rw [hs', R.deg_out_relay, R.relWL_relay _ _ _ _ ht', R.relWR_relay _ _ _ _ ht', R.relWL_add_relWR_node]
  have hcast : R.eHost (R.eHost.symm h) = h := R.eHost.apply_symm_apply h
  have hres := hgen (R.eHost.symm h) (by simpa only [hcast] using hh)
    (s.cast (congrArg R.numSlots hcast.symm))
  generalize R.eHost (R.eHost.symm h) = h' at hcast hres
  subst hcast
  exact hres

private abbrev PortOut (h : Fin R.H_out) (s : Fin (R.numSlots h)) (x : Fin R.μ → Bool) :=
  (Σ' (e' : Fin R.E_out) (_ : R.src_out e' = ⟨h, s⟩), Fin (R.width_out e' x)) ⊕
  (Σ' (e' : Fin R.E_out) (_ : R.dst_out e' = ⟨h, s⟩),
    Fin (R.width_out e' (xorVec x (R.shift_out e'))))

private abbrev PortIn (v : Fin R.H) (x : Fin R.μ → Bool) :=
  (Σ' (e : Fin R.E) (_ : R.src e = v), Fin (R.width e x)) ⊕
  (Σ' (e : Fin R.E) (_ : R.dst e = v), Fin (R.width e (xorVec x (R.shift e))))

private noncomputable def leafDeltaInv (e : Fin R.E) (hnk : R.isKeep e = false)
    (x : Fin R.μ → Bool) (s : Fin R.S_split) : Fin R.S_split :=
  sliceShift (R.nodeOff (R.dst e) (R.dstLeaf e hnk) x)
    (R.nodeOff (R.src e) (R.srcLeaf e hnk) (xorVec x (R.shift e))) R.S_split R.hS s

private lemma leafDelta_leafDeltaInv (e : Fin R.E) (hnk : R.isKeep e = false)
    (x : Fin R.μ → Bool) (s : Fin R.S_split) :
    R.leafDelta e hnk (xorVec x (R.shift e)) (R.leafDeltaInv e hnk x s) = s := by
  dsimp only [leafDelta, leafDeltaInv]
  rw [xorVec_invol]
  exact sliceShift_invol _ _ R.S_split R.hS s

private lemma leafDelta_eq_iff (e : Fin R.E) (hnk : R.isKeep e = false)
    (x : Fin R.μ → Bool) (s₁ s₂ : Fin R.S_split) :
    s₂ = R.leafDelta e hnk (xorVec x (R.shift e)) s₁ ↔ s₁ = R.leafDeltaInv e hnk x s₂ := by
  constructor
  · intro h; rw [h]; dsimp only [leafDelta, leafDeltaInv]; rw [xorVec_invol]
    exact (sliceShift_invol _ _ R.S_split R.hS s₁).symm
  · intro h; rw [h]; exact (R.leafDelta_leafDeltaInv e hnk x s₂).symm

private lemma src_eq_relaySlot_internal {v : Fin R.H} {i : Fin (R.treeSz v)} {s : Fin R.S_split}
    (hint : i.1 + 1 < R.dRel v) {e' : Fin R.E_out} (hs : R.src_out e' = R.relaySlot v i s) :
    e' = R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩)) := by
  have he : R.eEdge.symm e' = Sum.inr (Sum.inr ⟨v, i, s⟩) := by
    dsimp only [src_out] at hs
    cases hT : R.eEdge.symm e' with
    | inl ek =>
      rw [hT] at hs; dsimp only [srcT] at hs
      exact False.elim (R.origSlot_ne_relaySlot _ _ _ _ hs)
    | inr eR =>
      cases eR with
      | inl el =>
        rw [hT] at hs; dsimp only [srcT] at hs
        rcases R.relaySlot_inj hs with ⟨hv, hi, _⟩
        have hval : (R.srcLeaf el.1 el.2.1).1 = i.1 := finVal_eq_of_heq (congrArg R.treeSz hv) hi
        have hd_eq : R.dRel (R.src el.1) = R.dRel v := congrArg R.dRel hv
        dsimp only [srcLeaf, leafIdx] at hval; omega
      | inr et =>
        rw [hT] at hs; dsimp only [srcT] at hs
        rcases et with ⟨u, j, s'⟩
        rcases R.relaySlot_inj hs with ⟨hv, hi, hs'⟩
        dsimp only at hv hi hs'
        subst hv; subst hs'
        have hj : j = i := eq_of_heq hi
        subst hj; rfl
  exact R.eEdge.symm.injective (he.trans (R.eEdge.symm_apply_apply _).symm)

private lemma dst_eq_relaySlot_internal {v : Fin R.H} {i : Fin (R.treeSz v)} {s : Fin R.S_split}
    (hint : i.1 + 1 < R.dRel v) {e' : Fin R.E_out} (hd' : R.dst_out e' = R.relaySlot v i s) :
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    e' = R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨2 * (i.1 + 1) - 1, by omega⟩, s⟩)) ∨
    e' = R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨2 * (i.1 + 1), by omega⟩, s⟩)) := by
  intro hd htsz
  dsimp only [dst_out] at hd'
  cases hT : R.eEdge.symm e' with
  | inl ek =>
    rw [hT] at hd'; dsimp only [dstT] at hd'
    exact False.elim (R.origSlot_ne_relaySlot _ _ _ _ hd')
  | inr eR =>
    cases eR with
    | inl el =>
      rw [hT] at hd'; dsimp only [dstT] at hd'
      rcases R.relaySlot_inj hd' with ⟨hv, hi, _⟩
      have hval : (R.dstLeaf el.1 el.2.1).1 = i.1 := finVal_eq_of_heq (congrArg R.treeSz hv) hi
      have hd_eq : R.dRel (R.dst el.1) = R.dRel v := congrArg R.dRel hv
      dsimp only [dstLeaf, leafIdx] at hval; omega
    | inr et =>
      rw [hT] at hd'; dsimp only [dstT] at hd'
      rcases et with ⟨u, j, s'⟩
      by_cases hj0 : j.1 = 0
      · rw [dif_pos hj0] at hd'; exact False.elim (R.origSlot_ne_relaySlot _ _ _ _ hd')
      · rw [dif_neg hj0] at hd'
        rcases R.relaySlot_inj hd' with ⟨hv, hpar, hs'⟩
        dsimp only at hv hpar hs'
        subst hv; subst hs'
        have hparv := congrArg Fin.val (eq_of_heq hpar)
        dsimp only at hparv
        by_cases hjL : j.1 = 2 * (i.1 + 1) - 1
        · left
          apply R.eEdge.symm.injective
          rw [hT, R.eEdge.symm_apply_apply]
          congr 2; exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hjL) rfl))
        · right
          apply R.eEdge.symm.injective
          rw [hT, R.eEdge.symm_apply_apply]
          congr 2; exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext (by dsimp only; omega)) rfl))

private lemma eRP_src_val_eq (e₀ : Fin R.E) (hnk₀ : R.isKeep e₀ = false)
    {u₁ u₂ : Fin R.H} (hu : u₁ = u₂) (hs1 : R.src e₀ = u₁) (hs2 : R.src e₀ = u₂) :
    (R.eRP u₁ (Sum.inl ⟨e₀, hnk₀, hs1⟩)).1 = (R.eRP u₂ (Sum.inl ⟨e₀, hnk₀, hs2⟩)).1 := by
  subst hu; rfl

private lemma eRP_dst_val_eq (e₀ : Fin R.E) (hnk₀ : R.isKeep e₀ = false)
    {u₁ u₂ : Fin R.H} (hu : u₁ = u₂) (hd1 : R.dst e₀ = u₁) (hd2 : R.dst e₀ = u₂) :
    (R.eRP u₁ (Sum.inr ⟨e₀, hnk₀, hd1⟩)).1 = (R.eRP u₂ (Sum.inr ⟨e₀, hnk₀, hd2⟩)).1 := by
  subst hu; rfl

private lemma src_eq_relaySlot_leaf_src {v : Fin R.H} {i : Fin (R.treeSz v)} {s : Fin R.S_split}
    {x : Fin R.μ → Bool} (hleaf : ¬ i.1 + 1 < R.dRel v)
    {e : Fin R.E} {hnk : R.isKeep e = false} {hs_e : R.src e = v}
    (hrv : (R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
      have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ =
      Sum.inl ⟨e, hnk, hs_e⟩)
    {e' : Fin R.E_out} (hs : R.src_out e' = R.relaySlot v i s) (hw : 0 < R.width_out e' x) :
    e' = R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩)) ∨
    e' = R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s, R.leafDelta e hnk x s⟩)) := by
  dsimp only [src_out, width_out] at hs hw
  cases hT : R.eEdge.symm e' with
  | inl ek =>
    rw [hT] at hs; dsimp only [srcT] at hs
    exact False.elim (R.origSlot_ne_relaySlot _ _ _ _ hs)
  | inr eR =>
    cases eR with
    | inl el =>
      rw [hT] at hs hw; dsimp only [srcT, widthT] at hs hw
      rcases el with ⟨e₀, hnk₀, s₁, s₂⟩
      rcases R.relaySlot_inj hs with ⟨hv, hi, hs1⟩
      dsimp only at hv hi hs1
      have hval : (R.srcLeaf e₀ hnk₀).1 = i.1 := finVal_eq_of_heq (congrArg R.treeSz hv) hi
      have hd_eq : R.dRel (R.src e₀) = R.dRel v := congrArg R.dRel hv
      have hpeq := R.eRP_src_val_eq e₀ hnk₀ hv rfl hv
      dsimp only [srcLeaf, leafIdx] at hval
      have hp : (⟨i.1 + 1 - R.dRel v, by
          have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ :
          Fin (R.dRel v)) = R.eRP v (Sum.inl ⟨e₀, hnk₀, hv⟩) :=
        Fin.ext (by dsimp only; omega)
      have heq0 : (Sum.inl ⟨e, hnk, hs_e⟩ : R.RP v) = Sum.inl ⟨e₀, hnk₀, hv⟩ := by
        rw [← hrv, hp, (R.eRP v).symm_apply_apply]
      have he0 : e₀ = e := (congrArg (fun z : R.RP v => match z with
        | Sum.inl ⟨a, _, _⟩ => a | Sum.inr ⟨a, _, _⟩ => a) heq0).symm
      subst he0; subst hs1
      have hs2 : s₂ = R.leafDelta e₀ hnk₀ x s₁ := by
        by_contra hne; rw [if_neg hne] at hw; omega
      subst hs2
      right; apply R.eEdge.symm.injective; rw [hT, R.eEdge.symm_apply_apply]
    | inr et =>
      rw [hT] at hs; dsimp only [srcT] at hs
      rcases et with ⟨u, j, s'⟩
      rcases R.relaySlot_inj hs with ⟨hv, hj, hs'⟩
      dsimp only at hv hj hs'
      subst hv; subst hs'; have hj' : j = i := eq_of_heq hj; subst hj'
      left; apply R.eEdge.symm.injective; rw [hT, R.eEdge.symm_apply_apply]

private lemma dst_eq_relaySlot_leaf_src_false {v : Fin R.H} {i : Fin (R.treeSz v)} {s : Fin R.S_split}
    (hleaf : ¬ i.1 + 1 < R.dRel v)
    {e : Fin R.E} {hnk : R.isKeep e = false} {hs_e : R.src e = v}
    (hrv : (R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
      have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ =
      Sum.inl ⟨e, hnk, hs_e⟩)
    {e' : Fin R.E_out} (hd' : R.dst_out e' = R.relaySlot v i s) : False := by
  dsimp only [dst_out] at hd'
  cases hT : R.eEdge.symm e' with
  | inl ek =>
    rw [hT] at hd'; dsimp only [dstT] at hd'
    exact R.origSlot_ne_relaySlot _ _ _ _ hd'
  | inr eR =>
    cases eR with
    | inl el =>
      rw [hT] at hd'; dsimp only [dstT] at hd'
      rcases el with ⟨e₀, hnk₀, _, _⟩
      rcases R.relaySlot_inj hd' with ⟨hv, hi, _⟩
      dsimp only at hv hi
      have hval : (R.dstLeaf e₀ hnk₀).1 = i.1 := finVal_eq_of_heq (congrArg R.treeSz hv) hi
      have hd_eq : R.dRel (R.dst e₀) = R.dRel v := congrArg R.dRel hv
      have hpeq := R.eRP_dst_val_eq e₀ hnk₀ hv rfl hv
      dsimp only [dstLeaf, leafIdx] at hval
      have hp : (⟨i.1 + 1 - R.dRel v, by
          have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ :
          Fin (R.dRel v)) = R.eRP v (Sum.inr ⟨e₀, hnk₀, hv⟩) :=
        Fin.ext (by dsimp only; omega)
      have hcontr : (Sum.inl ⟨e, hnk, hs_e⟩ : R.RP v) = Sum.inr ⟨e₀, hnk₀, hv⟩ := by
        rw [← hrv, hp, (R.eRP v).symm_apply_apply]
      cases hcontr
    | inr et =>
      rw [hT] at hd'; dsimp only [dstT] at hd'
      rcases et with ⟨u, j, s'⟩
      by_cases hj0 : j.1 = 0
      · rw [dif_pos hj0] at hd'; exact R.origSlot_ne_relaySlot _ _ _ _ hd'
      · rw [dif_neg hj0] at hd'
        rcases R.relaySlot_inj hd' with ⟨hv, hpar, _⟩
        dsimp only at hv hpar
        subst hv
        have hparv := congrArg Fin.val (eq_of_heq hpar)
        dsimp only at hparv
        have hd := R.dRel_pos_of_tree j; have htsz := R.treeSz_eq_of_pos hd; have := j.2
        omega

private lemma src_eq_relaySlot_leaf_dst {v : Fin R.H} {i : Fin (R.treeSz v)} {s : Fin R.S_split}
    (hleaf : ¬ i.1 + 1 < R.dRel v)
    {e : Fin R.E} {hnk : R.isKeep e = false} {hd_e : R.dst e = v}
    (hrv : (R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
      have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ =
      Sum.inr ⟨e, hnk, hd_e⟩)
    {e' : Fin R.E_out} (hs : R.src_out e' = R.relaySlot v i s) :
    e' = R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩)) := by
  dsimp only [src_out] at hs
  cases hT : R.eEdge.symm e' with
  | inl ek =>
    rw [hT] at hs; dsimp only [srcT] at hs
    exact False.elim (R.origSlot_ne_relaySlot _ _ _ _ hs)
  | inr eR =>
    cases eR with
    | inl el =>
      rw [hT] at hs; dsimp only [srcT] at hs
      rcases el with ⟨e₀, hnk₀, _, _⟩
      rcases R.relaySlot_inj hs with ⟨hv, hi, _⟩
      dsimp only at hv hi
      have hval : (R.srcLeaf e₀ hnk₀).1 = i.1 := finVal_eq_of_heq (congrArg R.treeSz hv) hi
      have hd_eq : R.dRel (R.src e₀) = R.dRel v := congrArg R.dRel hv
      have hpeq := R.eRP_src_val_eq e₀ hnk₀ hv rfl hv
      dsimp only [srcLeaf, leafIdx] at hval
      have hp : (⟨i.1 + 1 - R.dRel v, by
          have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ :
          Fin (R.dRel v)) = R.eRP v (Sum.inl ⟨e₀, hnk₀, hv⟩) :=
        Fin.ext (by dsimp only; omega)
      have hcontr : (Sum.inr ⟨e, hnk, hd_e⟩ : R.RP v) = Sum.inl ⟨e₀, hnk₀, hv⟩ := by
        rw [← hrv, hp, (R.eRP v).symm_apply_apply]
      cases hcontr
    | inr et =>
      rw [hT] at hs; dsimp only [srcT] at hs
      rcases et with ⟨u, j, s'⟩
      rcases R.relaySlot_inj hs with ⟨hv, hj, hs'⟩
      dsimp only at hv hj hs'
      subst hv; subst hs'; have hj' : j = i := eq_of_heq hj; subst hj'
      apply R.eEdge.symm.injective; rw [hT, R.eEdge.symm_apply_apply]

private lemma dst_eq_relaySlot_leaf_dst {v : Fin R.H} {i : Fin (R.treeSz v)} {s : Fin R.S_split}
    {x : Fin R.μ → Bool} (hleaf : ¬ i.1 + 1 < R.dRel v)
    {e : Fin R.E} {hnk : R.isKeep e = false} {hd_e : R.dst e = v}
    (hrv : (R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
      have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ =
      Sum.inr ⟨e, hnk, hd_e⟩)
    {e' : Fin R.E_out} (hd' : R.dst_out e' = R.relaySlot v i s)
    (hw : 0 < R.width_out e' (xorVec x (R.shift_out e'))) :
    e' = R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, R.leafDeltaInv e hnk x s, s⟩)) := by
  dsimp only [dst_out, width_out, shift_out] at hd' hw
  cases hT : R.eEdge.symm e' with
  | inl ek =>
    rw [hT] at hd'; dsimp only [dstT] at hd'
    exact False.elim (R.origSlot_ne_relaySlot _ _ _ _ hd')
  | inr eR =>
    cases eR with
    | inl el =>
      rw [hT] at hd' hw; dsimp only [dstT, widthT, shiftT] at hd' hw
      rcases el with ⟨e₀, hnk₀, s₁, s₂⟩
      rcases R.relaySlot_inj hd' with ⟨hv, hi, hs2⟩
      dsimp only at hv hi hs2
      have hval : (R.dstLeaf e₀ hnk₀).1 = i.1 := finVal_eq_of_heq (congrArg R.treeSz hv) hi
      have hd_eq : R.dRel (R.dst e₀) = R.dRel v := congrArg R.dRel hv
      have hpeq := R.eRP_dst_val_eq e₀ hnk₀ hv rfl hv
      dsimp only [dstLeaf, leafIdx] at hval
      have hp : (⟨i.1 + 1 - R.dRel v, by
          have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ :
          Fin (R.dRel v)) = R.eRP v (Sum.inr ⟨e₀, hnk₀, hv⟩) :=
        Fin.ext (by dsimp only; omega)
      have heq0 : (Sum.inr ⟨e, hnk, hd_e⟩ : R.RP v) = Sum.inr ⟨e₀, hnk₀, hv⟩ := by
        rw [← hrv, hp, (R.eRP v).symm_apply_apply]
      have he0 : e₀ = e := (congrArg (fun z : R.RP v => match z with
        | Sum.inl ⟨a, _, _⟩ => a | Sum.inr ⟨a, _, _⟩ => a) heq0).symm
      subst he0; subst hs2
      have hs1 : s₁ = R.leafDeltaInv e₀ hnk₀ x s₂ := by
        rw [← R.leafDelta_eq_iff e₀ hnk₀ x s₁ s₂]
        by_contra hne; rw [if_neg hne] at hw; omega
      subst hs1
      apply R.eEdge.symm.injective; rw [hT, R.eEdge.symm_apply_apply]
    | inr et =>
      rw [hT] at hd'; dsimp only [dstT] at hd'
      rcases et with ⟨u, j, s'⟩
      by_cases hj0 : j.1 = 0
      · rw [dif_pos hj0] at hd'; exact False.elim (R.origSlot_ne_relaySlot _ _ _ _ hd')
      · rw [dif_neg hj0] at hd'
        rcases R.relaySlot_inj hd' with ⟨hv, hpar, _⟩
        dsimp only at hv hpar
        subst hv
        have hparv := congrArg Fin.val (eq_of_heq hpar)
        dsimp only at hparv
        have hd := R.dRel_pos_of_tree j; have htsz := R.treeSz_eq_of_pos hd; have := j.2
        omega

private lemma leaf_src_eq {v : Fin R.H} {i : Fin (R.treeSz v)} (hleaf : ¬ i.1 + 1 < R.dRel v)
    {e : Fin R.E} {hnk : R.isKeep e = false} {hs_e : R.src e = v}
    (hrv : (R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
      have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ =
      Sum.inl ⟨e, hnk, hs_e⟩) :
    R.relaySlot (R.src e) (R.srcLeaf e hnk) = R.relaySlot v i := by
  funext s
  have h1 : ∀ {u : Fin R.H} (hu : R.src e = u) (j : Fin (R.treeSz u)),
      (R.eRP u).symm ⟨j.1 + 1 - R.dRel u, by
        have hd := R.dRel_pos_of_tree j; have htsz := R.treeSz_eq_of_pos hd; have := j.2; omega⟩ =
        Sum.inl ⟨e, hnk, hu⟩ →
      ¬ j.1 + 1 < R.dRel u →
      R.relaySlot (R.src e) (R.srcLeaf e hnk) s = R.relaySlot u j s := by
    intro u hu j hj hjleaf
    subst hu
    have hj_eq : R.srcLeaf e hnk = j := by
      have hp := congrArg (R.eRP (R.src e)) hj
      rw [(R.eRP (R.src e)).apply_symm_apply] at hp
      ext; dsimp only [srcLeaf, leafIdx]
      have hv := congrArg Fin.val hp; dsimp only at hv
      have hd := R.dRel_pos_of_tree j; omega
    rw [hj_eq]
  exact h1 hs_e i hrv hleaf

private lemma leaf_dst_eq {v : Fin R.H} {i : Fin (R.treeSz v)} (hleaf : ¬ i.1 + 1 < R.dRel v)
    {e : Fin R.E} {hnk : R.isKeep e = false} {hd_e : R.dst e = v}
    (hrv : (R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
      have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ =
      Sum.inr ⟨e, hnk, hd_e⟩) :
    R.relaySlot (R.dst e) (R.dstLeaf e hnk) = R.relaySlot v i := by
  funext s
  have h1 : ∀ {u : Fin R.H} (hu : R.dst e = u) (j : Fin (R.treeSz u)),
      (R.eRP u).symm ⟨j.1 + 1 - R.dRel u, by
        have hd := R.dRel_pos_of_tree j; have htsz := R.treeSz_eq_of_pos hd; have := j.2; omega⟩ =
        Sum.inr ⟨e, hnk, hu⟩ →
      ¬ j.1 + 1 < R.dRel u →
      R.relaySlot (R.dst e) (R.dstLeaf e hnk) s = R.relaySlot u j s := by
    intro u hu j hj hjleaf
    subst hu
    have hj_eq : R.dstLeaf e hnk = j := by
      have hp := congrArg (R.eRP (R.dst e)) hj
      rw [(R.eRP (R.dst e)).apply_symm_apply] at hp
      ext; dsimp only [dstLeaf, leafIdx]
      have hv := congrArg Fin.val hp; dsimp only at hv
      have hd := R.dRel_pos_of_tree j; omega
    rw [hj_eq]
  exact h1 hd_e i hrv hleaf

private lemma nodeSliceW_eq_of_relaySlot_eq {u₁ u₂ : Fin R.H}
    {i₁ : Fin (R.treeSz u₁)} {i₂ : Fin (R.treeSz u₂)} {s : Fin R.S_split}
    (h : R.relaySlot u₁ i₁ s = R.relaySlot u₂ i₂ s) (x : Fin R.μ → Bool) :
    R.nodeSliceW u₁ i₁ s x = R.nodeSliceW u₂ i₂ s x := by
  rcases R.relaySlot_inj h with ⟨hu, hi, _⟩
  subst hu; have hi' : i₁ = i₂ := eq_of_heq hi; subst hi'; rfl

private lemma src_tree (v : Fin R.H) (i : Fin (R.treeSz v)) (s : Fin R.S_split) :
    R.src_out (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))) =
      ⟨R.relayHost v i, s.cast (R.numSlots_relay v i).symm⟩ :=
  R.src_out_eEdge _

private lemma dst_tree_child_L {v : Fin R.H} {i : Fin (R.treeSz v)} {s : Fin R.S_split}
    (hint : i.1 + 1 < R.dRel v) :
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    R.dst_out (R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨2 * (i.1 + 1) - 1, by omega⟩, s⟩))) =
      ⟨R.relayHost v i, s.cast (R.numSlots_relay v i).symm⟩ := by
  intro hd htsz
  rw [dst_out_eEdge]; dsimp only [dstT]; rw [dif_neg (by omega)]
  exact congrArg (fun j => R.relaySlot v j s) (Fin.ext (by dsimp only; omega))

private lemma dst_tree_child_R {v : Fin R.H} {i : Fin (R.treeSz v)} {s : Fin R.S_split}
    (hint : i.1 + 1 < R.dRel v) :
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    R.dst_out (R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨2 * (i.1 + 1), by omega⟩, s⟩))) =
      ⟨R.relayHost v i, s.cast (R.numSlots_relay v i).symm⟩ := by
  intro hd htsz
  rw [dst_out_eEdge]; dsimp only [dstT]; rw [dif_neg (by omega)]
  exact congrArg (fun j => R.relaySlot v j s) (Fin.ext (by dsimp only; omega))

private lemma width_tree_dst (v : Fin R.H) (j : Fin (R.treeSz v)) (s : Fin R.S_split)
    (x : Fin R.μ → Bool) :
    R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨v, j, s⟩)))
      (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨v, j, s⟩))))) =
      R.nodeSliceW v j s x := by
  rw [shift_out_eEdge]; dsimp only [shiftT]; rw [xorVec_zero, width_out_eEdge]; rfl

private lemma width_tree_dst_sc (v : Fin R.H) (j : Fin (R.treeSz v)) (s : Fin R.S_split)
    (x : Fin R.μ → Bool) :
    R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨v, j, s⟩)))
      (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨v, j, s⟩))))) =
      sliceCount (R.nodeOff v j x) (R.nodeSubW v j x) R.S_split s :=
  R.width_tree_dst v j s x

private lemma width_leaf_dst {v : Fin R.H} {i : Fin (R.treeSz v)} {s : Fin R.S_split}
    {x : Fin R.μ → Bool} (hleaf : ¬ i.1 + 1 < R.dRel v)
    {e : Fin R.E} {hnk : R.isKeep e = false} {hd_e : R.dst e = v}
    (hrv : (R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
      have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ =
      Sum.inr ⟨e, hnk, hd_e⟩) :
    let e_lf := R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, R.leafDeltaInv e hnk x s, s⟩))
    R.width_out e_lf (xorVec x (R.shift_out e_lf)) = R.nodeSliceW v i s x := by
  intro e_lf
  rw [shift_out_eEdge, width_out_eEdge]; dsimp only [shiftT, widthT]
  rw [if_pos (R.leafDelta_leafDeltaInv e hnk x s).symm]
  have h1 := R.nodeSliceW_leaf_eq e hnk (xorVec x (R.shift e)) (R.leafDeltaInv e hnk x s)
  rw [xorVec_invol, R.leafDelta_leafDeltaInv e hnk x s] at h1
  rw [← h1]
  exact R.nodeSliceW_eq_of_relaySlot_eq (congrFun (R.leaf_dst_eq hleaf hrv) s) x

private noncomputable def relPortTo_leaf (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool) (hleaf : ¬ i.1 + 1 < R.dRel v)
    (rp : R.RP v)
    (hrv : (R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
      have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ = rp)
    (q : Fin (2 * (R.relWL_node v i s x + R.relWR_node v i s x))) :
    R.PortOut (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm) x :=
  let e_par := R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))
  let htot := R.relWL_add_relWR_node v i s x
  match rp, hrv with
  | Sum.inl ⟨e, hnk, _⟩, hrv =>
    let e_lf := R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s, R.leafDelta e hnk x s⟩))
    if h1 : q.1 < R.nodeSliceW v i s x then
      Sum.inl ⟨e_par, R.src_tree v i s, ⟨q.1, by rw [R.width_out_eEdge]; exact h1⟩⟩
    else
      Sum.inl ⟨e_lf, by rw [src_out_eEdge]; exact congrFun (R.leaf_src_eq hleaf hrv) s,
        ⟨q.1 - R.nodeSliceW v i s x, by
          rw [width_out_eEdge]; dsimp only [widthT]; rw [if_pos rfl]
          rw [R.nodeSliceW_eq_of_relaySlot_eq (congrFun (R.leaf_src_eq hleaf hrv) s) x]
          have := q.2; omega⟩⟩
  | Sum.inr ⟨e, hnk, _⟩, hrv =>
    let e_lf := R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, R.leafDeltaInv e hnk x s, s⟩))
    if h1 : q.1 < R.nodeSliceW v i s x then
      Sum.inl ⟨e_par, R.src_tree v i s, ⟨q.1, by rw [R.width_out_eEdge]; exact h1⟩⟩
    else
      Sum.inr ⟨e_lf, by rw [dst_out_eEdge]; exact congrFun (R.leaf_dst_eq hleaf hrv) s,
        ⟨q.1 - R.nodeSliceW v i s x, by
          rw [R.width_leaf_dst hleaf hrv]; have := q.2; omega⟩⟩

private noncomputable def relPortTo_node (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool)
    (q : Fin (2 * (R.relWL_node v i s x + R.relWR_node v i s x))) :
    R.PortOut (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm) x :=
  let e_par := R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))
  let htot := R.relWL_add_relWR_node v i s x
  if hint : i.1 + 1 < R.dRel v then
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    let iL : Fin (R.treeSz v) := ⟨2 * (i.1 + 1) - 1, by omega⟩
    let iR : Fin (R.treeSz v) := ⟨2 * (i.1 + 1), by omega⟩
    let e_L := R.eEdge (Sum.inr (Sum.inr ⟨v, iL, s⟩))
    let e_R := R.eEdge (Sum.inr (Sum.inr ⟨v, iR, s⟩))
    if h1 : q.1 < R.relWL_node v i s x + R.relWR_node v i s x then
      Sum.inl ⟨e_par, R.src_tree v i s, ⟨q.1, by rw [R.width_out_eEdge]; dsimp only [widthT]; rw [← htot]; exact h1⟩⟩
    else if h2 : q.1 < 2 * R.relWL_node v i s x + R.relWR_node v i s x then
      Sum.inr ⟨e_L, R.dst_tree_child_L hint,
        ⟨q.1 - (R.relWL_node v i s x + R.relWR_node v i s x), by
          rw [R.width_tree_dst]
          have hwL : R.relWL_node v i s x = R.nodeSliceW v iL s x := by dsimp only [relWL_node]; rw [dif_pos hint]
          omega⟩⟩
    else
      Sum.inr ⟨e_R, R.dst_tree_child_R hint,
        ⟨q.1 - (2 * R.relWL_node v i s x + R.relWR_node v i s x), by
          rw [R.width_tree_dst]
          have hwR : R.relWR_node v i s x = R.nodeSliceW v iR s x := by dsimp only [relWR_node]; rw [dif_pos hint]
          have := q.2; omega⟩⟩
  else
    R.relPortTo_leaf v i s x hint ((R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
      have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩) rfl q

private noncomputable def relPortInv_leaf (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool) (hleaf : ¬ i.1 + 1 < R.dRel v)
    (rp : R.RP v)
    (hrv : (R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
      have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ = rp)
    (z : R.PortOut (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm) x) :
    Fin (2 * (R.relWL_node v i s x + R.relWR_node v i s x)) :=
  let e_par := R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))
  let htot := R.relWL_add_relWR_node v i s x
  match rp, hrv with
  | Sum.inl ⟨e, hnk, _⟩, hrv =>
    match z with
    | Sum.inl ⟨e', hs, b⟩ =>
      if hp' : e' = e_par then
        ⟨b.1, by
          have hb : b.1 < R.width_out e_par x := by subst hp'; exact b.2
          rw [R.width_out_eEdge] at hb; dsimp only [widthT] at hb; rw [← htot] at hb; omega⟩
      else
        ⟨R.nodeSliceW v i s x + b.1, by
          have hl' := (R.src_eq_relaySlot_leaf_src hleaf hrv hs (Nat.lt_of_le_of_lt (Nat.zero_le _) b.2)).resolve_left hp'
          have hb : b.1 < R.width_out (R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s, R.leafDelta e hnk x s⟩))) x := by
            subst hl'; exact b.2
          rw [R.width_out_eEdge] at hb; dsimp only [widthT] at hb; rw [if_pos rfl] at hb
          rw [R.nodeSliceW_eq_of_relaySlot_eq (congrFun (R.leaf_src_eq hleaf hrv) s) x] at hb
          omega⟩
    | Sum.inr ⟨_, hd', _⟩ => False.elim (R.dst_eq_relaySlot_leaf_src_false hleaf hrv hd')
  | Sum.inr ⟨e, hnk, _⟩, hrv =>
    match z with
    | Sum.inl ⟨e', hs, b⟩ =>
      ⟨b.1, by
        have hp' := R.src_eq_relaySlot_leaf_dst hleaf hrv hs
        have hb : b.1 < R.width_out e_par x := by subst hp'; exact b.2
        rw [R.width_out_eEdge] at hb; dsimp only [widthT] at hb; rw [← htot] at hb; omega⟩
    | Sum.inr ⟨e', hd', b⟩ =>
      ⟨R.nodeSliceW v i s x + b.1, by
        have hl' := R.dst_eq_relaySlot_leaf_dst hleaf hrv hd' (Nat.lt_of_le_of_lt (Nat.zero_le _) b.2)
        have hb : b.1 < R.width_out (R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, R.leafDeltaInv e hnk x s, s⟩)))
            (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, R.leafDeltaInv e hnk x s, s⟩))))) := by
          subst hl'; exact b.2
        rw [R.width_leaf_dst hleaf hrv] at hb; omega⟩

private noncomputable def relPortInv_node (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool)
    (z : R.PortOut (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm) x) :
    Fin (2 * (R.relWL_node v i s x + R.relWR_node v i s x)) :=
  let e_par := R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))
  let htot := R.relWL_add_relWR_node v i s x
  if hint : i.1 + 1 < R.dRel v then
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    let e_L := R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨2 * (i.1 + 1) - 1, by omega⟩, s⟩))
    match z with
    | Sum.inl ⟨e', hs, b⟩ =>
      ⟨b.1, by
        have he : e' = e_par := R.src_eq_relaySlot_internal hint hs
        have hb : b.1 < R.width_out e_par x := by subst he; exact b.2
        rw [R.width_out_eEdge] at hb; dsimp only [widthT] at hb; rw [← htot] at hb; omega⟩
    | Sum.inr ⟨e', hd', b⟩ =>
      if hL : e' = e_L then
        ⟨R.relWL_node v i s x + R.relWR_node v i s x + b.1, by
          have hb : b.1 < R.width_out e_L (xorVec x (R.shift_out e_L)) := by subst hL; exact b.2
          rw [R.width_tree_dst] at hb
          have hwL : R.relWL_node v i s x = R.nodeSliceW v ⟨2 * (i.1 + 1) - 1, by omega⟩ s x := by
            dsimp only [relWL_node]; rw [dif_pos hint]
          omega⟩
      else
        ⟨2 * R.relWL_node v i s x + R.relWR_node v i s x + b.1, by
          have hR := (R.dst_eq_relaySlot_internal hint hd').resolve_left hL
          have hb : b.1 < R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨2 * (i.1 + 1), by omega⟩, s⟩)))
              (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨2 * (i.1 + 1), by omega⟩, s⟩))))) := by
            subst hR; exact b.2
          rw [R.width_tree_dst] at hb
          have hwR : R.relWR_node v i s x = R.nodeSliceW v ⟨2 * (i.1 + 1), by omega⟩ s x := by
            dsimp only [relWR_node]; rw [dif_pos hint]
          omega⟩
  else
    R.relPortInv_leaf v i s x hint ((R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
      have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩) rfl z

private lemma relPort_left_inv_node (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool)
    (q : Fin (2 * (R.relWL_node v i s x + R.relWR_node v i s x))) :
    R.relPortInv_node v i s x (R.relPortTo_node v i s x q) = q := by
  dsimp only [relPortTo_node, relPortInv_node]
  by_cases hint : i.1 + 1 < R.dRel v
  · rw [dif_pos hint, dif_pos hint]
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    have hne : R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨2 * (i.1 + 1), by omega⟩, s⟩)) ≠
        R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨2 * (i.1 + 1) - 1, by omega⟩, s⟩)) := by
      intro h; have h1 := R.eEdge.injective h
      injection h1 with h2; injection h2 with h3
      have h4 := congrArg (fun z : Fin (R.treeSz v) × Fin R.S_split => z.1.1) (eq_of_heq (Sigma.ext_iff.mp h3).2)
      dsimp only at h4; omega
    split_ifs with h1 h2
    · ext; rfl
    · simp only [↓reduceDIte]; ext; dsimp only; omega
    · simp only [hne, ↓reduceDIte]; ext; dsimp only; omega
  · rw [dif_neg hint, dif_neg hint]
    have hgen : ∀ (rp : R.RP v) (hrv : (R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
        have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ = rp),
        R.relPortInv_leaf v i s x hint rp hrv (R.relPortTo_leaf v i s x hint rp hrv q) = q := by
      rintro (⟨e, hnk, hs_e⟩ | ⟨e, hnk, hd_e⟩) hrv
      · dsimp only [relPortTo_leaf, relPortInv_leaf]
        have hne : R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s, R.leafDelta e hnk x s⟩)) ≠
            R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩)) := by
          intro h; have := R.eEdge.injective h; cases this
        split_ifs with h1
        · simp only [↓reduceDIte]
        · simp only [hne, ↓reduceDIte]; ext; dsimp only; omega
      · dsimp only [relPortTo_leaf, relPortInv_leaf]
        split_ifs with h1
        · ext; rfl
        · ext; dsimp only; omega
    exact hgen _ rfl

private lemma relPort_right_inv_node (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool)
    (z : R.PortOut (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm) x) :
    R.relPortTo_node v i s x (R.relPortInv_node v i s x z) = z := by
  dsimp only [relPortTo_node, relPortInv_node]
  have htot := R.relWL_add_relWR_node v i s x
  by_cases hint : i.1 + 1 < R.dRel v
  · rw [dif_pos hint, dif_pos hint]
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    have hne : R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨2 * (i.1 + 1), by omega⟩, s⟩)) ≠
        R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨2 * (i.1 + 1) - 1, by omega⟩, s⟩)) := by
      intro h; have h1 := R.eEdge.injective h
      injection h1 with h2; injection h2 with h3
      have h4 := congrArg (fun z : Fin (R.treeSz v) × Fin R.S_split => z.1.1) (eq_of_heq (Sigma.ext_iff.mp h3).2)
      dsimp only at h4; omega
    rcases z with ⟨e', hs, b⟩ | ⟨e', hd', b⟩
    · have he := R.src_eq_relaySlot_internal hint hs; subst he
      have hb : b.1 < R.relWL_node v i s x + R.relWR_node v i s x :=
        lt_of_lt_of_eq b.2 (by rw [R.width_out_eEdge]; dsimp only [widthT]; exact htot.symm)
      dsimp only; rw [dif_pos hb]
    · rcases R.dst_eq_relaySlot_internal hint hd' with rfl | rfl
      · have hb : b.1 < R.relWL_node v i s x :=
          lt_of_lt_of_eq b.2 (by rw [R.width_tree_dst]; dsimp only [relWL_node]; rw [dif_pos hint])
        simp only [↓reduceDIte]
        have h1 : ¬ (R.relWL_node v i s x + R.relWR_node v i s x + b.1 < R.relWL_node v i s x + R.relWR_node v i s x) := by omega
        have h2 : R.relWL_node v i s x + R.relWR_node v i s x + b.1 < 2 * R.relWL_node v i s x + R.relWR_node v i s x := by omega
        rw [dif_neg h1, dif_pos h2]
        congr 1; exact PSigma.ext rfl (heq_of_eq (PSigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))))
      · have hb : b.1 < R.relWR_node v i s x :=
          lt_of_lt_of_eq b.2 (by rw [R.width_tree_dst]; dsimp only [relWR_node]; rw [dif_pos hint])
        simp only [hne, ↓reduceDIte]
        have h1 : ¬ (2 * R.relWL_node v i s x + R.relWR_node v i s x + b.1 < R.relWL_node v i s x + R.relWR_node v i s x) := by omega
        have h2 : ¬ (2 * R.relWL_node v i s x + R.relWR_node v i s x + b.1 < 2 * R.relWL_node v i s x + R.relWR_node v i s x) := by omega
        rw [dif_neg h1, dif_neg h2]
        congr 1; exact PSigma.ext rfl (heq_of_eq (PSigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))))
  · rw [dif_neg hint, dif_neg hint]
    have hgen : ∀ (rp : R.RP v) (hrv : (R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
        have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ = rp),
        R.relPortTo_leaf v i s x hint rp hrv (R.relPortInv_leaf v i s x hint rp hrv z) = z := by
      rintro (⟨e, hnk, hs_e⟩ | ⟨e, hnk, hd_e⟩) hrv
      · dsimp only [relPortTo_leaf, relPortInv_leaf]
        have hne : R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s, R.leafDelta e hnk x s⟩)) ≠
            R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩)) := by
          intro h; have := R.eEdge.injective h; cases this
        rcases z with ⟨e', hs, b⟩ | ⟨e', hd', _⟩
        · rcases R.src_eq_relaySlot_leaf_src hint hrv hs (Nat.lt_of_le_of_lt (Nat.zero_le _) b.2) with rfl | rfl
          · have hb : b.1 < R.nodeSliceW v i s x := lt_of_lt_of_eq b.2 (R.width_out_eEdge _ x)
            simp only [↓reduceDIte]; rw [dif_pos hb]
          · have hb : b.1 < R.nodeSliceW v i s x :=
              lt_of_lt_of_eq b.2 (by
                rw [R.width_out_eEdge]; dsimp only [widthT]; rw [if_pos rfl]
                exact R.nodeSliceW_eq_of_relaySlot_eq (congrFun (R.leaf_src_eq hint hrv) s) x)
            simp only [hne, ↓reduceDIte]; rw [dif_neg (by omega)]
            congr 1; exact PSigma.ext rfl (heq_of_eq (PSigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))))
        · exact False.elim (R.dst_eq_relaySlot_leaf_src_false hint hrv hd')
      · dsimp only [relPortTo_leaf, relPortInv_leaf]
        rcases z with ⟨e', hs, b⟩ | ⟨e', hd', b⟩
        · have hp' := R.src_eq_relaySlot_leaf_dst hint hrv hs; subst hp'
          have hb : b.1 < R.nodeSliceW v i s x := lt_of_lt_of_eq b.2 (R.width_out_eEdge _ x)
          dsimp only; rw [dif_pos hb]
        · have hl' := R.dst_eq_relaySlot_leaf_dst hint hrv hd' (Nat.lt_of_le_of_lt (Nat.zero_le _) b.2)
          subst hl'
          have hb : b.1 < R.nodeSliceW v i s x := lt_of_lt_of_eq b.2 (R.width_leaf_dst hint hrv)
          dsimp only; rw [dif_neg (by omega)]
          congr 1; exact PSigma.ext rfl (heq_of_eq (PSigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))))
    exact hgen _ rfl

private noncomputable def relPortEquiv_node (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool) :
    Fin (2 * (R.relWL_node v i s x + R.relWR_node v i s x)) ≃
      R.PortOut (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm) x :=
  ⟨R.relPortTo_node v i s x, R.relPortInv_node v i s x,
   R.relPort_left_inv_node v i s x, R.relPort_right_inv_node v i s x⟩

private noncomputable def relPortEquiv_aux (t : R.HostT) (ht : R.eHost t ∉ Set.range R.origHost)
    (s' : Fin (R.numSlots (R.eHost t))) (x : Fin R.μ → Bool) :
    Fin (2 * (R.relWL (R.eHost t) ht s' x + R.relWR (R.eHost t) ht s' x)) ≃
      R.PortOut (R.eHost t) s' x :=
  match t, ht, s' with
  | Sum.inl v, ht, _ => False.elim (ht ⟨v, rfl⟩)
  | Sum.inr ⟨v, i⟩, ht, s' =>
    let s0 : Fin R.S_split := s'.cast (R.numSlots_relay v i)
    have hs' : s' = s0.cast (R.numSlots_relay v i).symm := Fin.ext rfl
    have ht' : R.relayHost v i ∉ Set.range R.origHost := ht
    (finCongr (by
      change 2 * (R.relWL (R.relayHost v i) ht' s' x + R.relWR (R.relayHost v i) ht' s' x) = _
      rw [hs', R.relWL_relay _ _ _ _ ht', R.relWR_relay _ _ _ _ ht'])).trans
    ((R.relPortEquiv_node v i s0 x).trans
      (Equiv.cast (by
        change R.PortOut (R.relayHost v i) (s0.cast _) x = R.PortOut (R.relayHost v i) s' x
        rw [hs'])))

private noncomputable def relPortEquiv_cast {h₁ h₂ : Fin R.H_out} (heq : h₁ = h₂)
    (h1 : h₁ ∉ Set.range R.origHost) (h2 : h₂ ∉ Set.range R.origHost)
    (s₂ : Fin (R.numSlots h₂)) (x : Fin R.μ → Bool)
    (e : Fin (2 * (R.relWL h₁ h1 (s₂.cast (congrArg R.numSlots heq.symm)) x +
        R.relWR h₁ h1 (s₂.cast (congrArg R.numSlots heq.symm)) x)) ≃
      R.PortOut h₁ (s₂.cast (congrArg R.numSlots heq.symm)) x) :
    Fin (2 * (R.relWL h₂ h2 s₂ x + R.relWR h₂ h2 s₂ x)) ≃ R.PortOut h₂ s₂ x := by
  subst heq; exact e

private noncomputable def relPortEquiv (h : Fin R.H_out) (hh : h ∉ Set.range R.origHost)
    (s : Fin (R.numSlots h)) (x : Fin R.μ → Bool) :
    Fin (2 * (R.relWL h hh s x + R.relWR h hh s x)) ≃ R.PortOut h s x :=
  have hcast : R.eHost (R.eHost.symm h) = h := R.eHost.apply_symm_apply h
  R.relPortEquiv_cast hcast (by simpa only [hcast] using hh) hh s x
    (R.relPortEquiv_aux (R.eHost.symm h) (by simpa only [hcast] using hh)
      (s.cast (congrArg R.numSlots hcast.symm)) x)

private lemma relPortEquiv_relay_eq (v : Fin R.H) (i : Fin (R.treeSz v)) (s : Fin R.S_split)
    (x : Fin R.μ → Bool) (hh : R.relayHost v i ∉ Set.range R.origHost)
    (q : Fin (2 * (R.relWL (R.relayHost v i) hh (s.cast (R.numSlots_relay v i).symm) x +
      R.relWR (R.relayHost v i) hh (s.cast (R.numSlots_relay v i).symm) x))) :
    R.relPortEquiv (R.relayHost v i) hh (s.cast (R.numSlots_relay v i).symm) x q =
      R.relPortEquiv_node v i s x (q.cast (by rw [R.relWL_relay, R.relWR_relay])) := by
  dsimp only [relPortEquiv]
  have hsym : R.eHost.symm (R.relayHost v i) = Sum.inr ⟨v, i⟩ := R.eHost.symm_apply_apply _
  have hgen : ∀ (t : R.HostT) (ht : t = Sum.inr ⟨v, i⟩) (hcast : R.eHost t = R.relayHost v i)
      (htnot : R.eHost t ∉ Set.range R.origHost),
      R.relPortEquiv_cast hcast htnot hh (s.cast (R.numSlots_relay v i).symm) x
        (R.relPortEquiv_aux t htnot
          ((s.cast (R.numSlots_relay v i).symm).cast (congrArg R.numSlots hcast.symm)) x) q =
      R.relPortEquiv_node v i s x (q.cast (by rw [R.relWL_relay, R.relWR_relay])) := by
    intro t ht hcast htnot; subst ht; rfl
  exact hgen _ hsym _ _

private lemma src_eq_origSlot {v : Fin R.H} {e' : Fin R.E_out}
    (hs : R.src_out e' = R.origSlot v) :
    ∃ (e : Fin R.E) (hk : R.isKeep e = true), R.src e = v ∧ e' = R.eEdge (Sum.inl ⟨e, hk⟩) := by
  dsimp only [src_out] at hs
  cases hT : R.eEdge.symm e' with
  | inl ek =>
    rw [hT] at hs; dsimp only [srcT] at hs
    have hv : R.src ek.1 = v := R.origHost.injective (congrArg Sigma.fst hs)
    exact ⟨ek.1, ek.2, hv, R.eEdge.symm.injective (hT.trans (R.eEdge.symm_apply_apply _).symm)⟩
  | inr eR =>
    cases eR with
    | inl _ => rw [hT] at hs; dsimp only [srcT] at hs; exact False.elim (R.origSlot_ne_relaySlot _ _ _ _ hs.symm)
    | inr _ => rw [hT] at hs; dsimp only [srcT] at hs; exact False.elim (R.origSlot_ne_relaySlot _ _ _ _ hs.symm)

private lemma dst_eq_origSlot {v : Fin R.H} {e' : Fin R.E_out}
    (hd' : R.dst_out e' = R.origSlot v) :
    (∃ (e : Fin R.E) (hk : R.isKeep e = true), R.dst e = v ∧ e' = R.eEdge (Sum.inl ⟨e, hk⟩)) ∨
    (∃ (hpos : 0 < R.treeSz v) (s' : Fin R.S_split),
      e' = R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨0, hpos⟩, s'⟩))) := by
  dsimp only [dst_out] at hd'
  cases hT : R.eEdge.symm e' with
  | inl ek =>
    rw [hT] at hd'; dsimp only [dstT] at hd'
    have hv : R.dst ek.1 = v := R.origHost.injective (congrArg Sigma.fst hd')
    left; exact ⟨ek.1, ek.2, hv, R.eEdge.symm.injective (hT.trans (R.eEdge.symm_apply_apply _).symm)⟩
  | inr eR =>
    cases eR with
    | inl _ => rw [hT] at hd'; dsimp only [dstT] at hd'; exact False.elim (R.origSlot_ne_relaySlot _ _ _ _ hd'.symm)
    | inr et =>
      rw [hT] at hd'; dsimp only [dstT] at hd'
      rcases et with ⟨u, j, s'⟩
      by_cases hj0 : j.1 = 0
      · rw [dif_pos hj0] at hd'
        have hu : u = v := R.origHost.injective (congrArg Sigma.fst hd')
        subst hu
        right; refine ⟨by have := j.2; omega, s', ?_⟩
        apply R.eEdge.symm.injective; rw [hT, R.eEdge.symm_apply_apply]
        congr 2; exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hj0) rfl))
      · rw [dif_neg hj0] at hd'; exact False.elim (R.origSlot_ne_relaySlot _ _ _ _ hd'.symm)

private lemma nodeSubW_root_eq (v : Fin R.H) (hpos : 0 < R.treeSz v) (x : Fin R.μ → Bool) :
    R.nodeSubW v ⟨0, hpos⟩ x =
      subWNode (R.dRel v) (R.dRel_pos_of_tree ⟨0, hpos⟩) (R.leafW v x) 1 (by omega)
        (by have := R.dRel_pos_of_tree ⟨0, hpos⟩; omega) := rfl

private noncomputable def origPortTo_slot (v : Fin R.H) (x : Fin R.μ → Bool)
    (z : R.PortIn v x) :
    R.PortOut (R.origHost v) ⟨0, by rw [R.numSlots_orig v]; omega⟩ x :=
  match z with
  | Sum.inl ⟨e, hs, b⟩ =>
    if hk : R.isKeep e = true then
      Sum.inl ⟨R.eEdge (Sum.inl ⟨e, hk⟩), by rw [src_out_eEdge]; dsimp only [srcT]; rw [hs]; rfl,
        b.cast (R.width_out_eEdge _ x).symm⟩
    else
      have hnk : R.isKeep e = false := Bool.eq_false_iff.mpr hk
      let p := R.eRP v (Sum.inl ⟨e, hnk, hs⟩)
      have hd : 1 ≤ R.dRel v := Nat.pos_of_ne_zero (by intro h0; have := p.2; omega)
      have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
      let root : Fin (R.treeSz v) := ⟨0, by omega⟩
      have hbw : R.width e x = R.leafW v x p := by
        dsimp only [leafW, p]; rw [(R.eRP v).symm_apply_apply]
      let t := ((dfsRootEquiv (R.dRel v) hd (R.leafW v x)).symm ⟨p, b.cast hbw⟩).cast
        (R.nodeSubW_root_eq v root.2 x).symm
      let sj := (sliceTotalEquiv (R.nodeOff v root x) (R.nodeSubW v root x) R.S_split R.hS).symm t
      Sum.inr ⟨R.eEdge (Sum.inr (Sum.inr ⟨v, root, sj.1⟩)),
        by rw [dst_out_eEdge]; dsimp only [dstT]; rw [dif_pos rfl]; rfl,
        sj.2.cast (R.width_tree_dst_sc v root sj.1 x).symm⟩
  | Sum.inr ⟨e, hd', b⟩ =>
    if hk : R.isKeep e = true then
      Sum.inr ⟨R.eEdge (Sum.inl ⟨e, hk⟩), by rw [dst_out_eEdge]; dsimp only [dstT]; rw [hd']; rfl,
        b.cast (by rw [shift_out_eEdge, width_out_eEdge]; rfl)⟩
    else
      have hnk : R.isKeep e = false := Bool.eq_false_iff.mpr hk
      let p := R.eRP v (Sum.inr ⟨e, hnk, hd'⟩)
      have hd : 1 ≤ R.dRel v := Nat.pos_of_ne_zero (by intro h0; have := p.2; omega)
      have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
      let root : Fin (R.treeSz v) := ⟨0, by omega⟩
      have hbw : R.width e (xorVec x (R.shift e)) = R.leafW v x p := by
        dsimp only [leafW, p]; rw [(R.eRP v).symm_apply_apply]
      let t := ((dfsRootEquiv (R.dRel v) hd (R.leafW v x)).symm ⟨p, b.cast hbw⟩).cast
        (R.nodeSubW_root_eq v root.2 x).symm
      let sj := (sliceTotalEquiv (R.nodeOff v root x) (R.nodeSubW v root x) R.S_split R.hS).symm t
      Sum.inr ⟨R.eEdge (Sum.inr (Sum.inr ⟨v, root, sj.1⟩)),
        by rw [dst_out_eEdge]; dsimp only [dstT]; rw [dif_pos rfl]; rfl,
        sj.2.cast (R.width_tree_dst_sc v root sj.1 x).symm⟩

private noncomputable def origPortInv_from_pb (v : Fin R.H) (x : Fin R.μ → Bool)
    (pb : Σ p : Fin (R.dRel v), Fin (R.leafW v x p)) : R.PortIn v x :=
  match hrv : (R.eRP v).symm pb.1 with
  | Sum.inl ⟨e, _, hs⟩ => Sum.inl ⟨e, hs, pb.2.cast (by dsimp only [leafW]; rw [hrv])⟩
  | Sum.inr ⟨e, _, hde⟩ => Sum.inr ⟨e, hde, pb.2.cast (by dsimp only [leafW]; rw [hrv])⟩

private lemma origPortInv_from_pb_inl (v : Fin R.H) (x : Fin R.μ → Bool)
    (e : Fin R.E) (hnk : R.isKeep e = false) (hs : R.src e = v) (b : Fin (R.width e x))
    (hbw : R.width e x = R.leafW v x (R.eRP v (Sum.inl ⟨e, hnk, hs⟩))) :
    R.origPortInv_from_pb v x ⟨R.eRP v (Sum.inl ⟨e, hnk, hs⟩), b.cast hbw⟩ =
      Sum.inl ⟨e, hs, b⟩ := by
  dsimp only [origPortInv_from_pb]
  split
  · rename_i e₀ hnk₀ hs₀ hrv
    have h1 := (R.eRP v).symm_apply_apply (Sum.inl ⟨e, hnk, hs⟩)
    rw [h1] at hrv; injection hrv with h2; cases h2; congr 1
  · rename_i _ _ _ hrv
    have h1 := (R.eRP v).symm_apply_apply (Sum.inl ⟨e, hnk, hs⟩)
    rw [h1] at hrv; cases hrv

private lemma origPortInv_from_pb_inr (v : Fin R.H) (x : Fin R.μ → Bool)
    (e : Fin R.E) (hnk : R.isKeep e = false) (hd' : R.dst e = v)
    (b : Fin (R.width e (xorVec x (R.shift e))))
    (hbw : R.width e (xorVec x (R.shift e)) = R.leafW v x (R.eRP v (Sum.inr ⟨e, hnk, hd'⟩))) :
    R.origPortInv_from_pb v x ⟨R.eRP v (Sum.inr ⟨e, hnk, hd'⟩), b.cast hbw⟩ =
      Sum.inr ⟨e, hd', b⟩ := by
  dsimp only [origPortInv_from_pb]
  split
  · rename_i _ _ _ hrv
    have h1 := (R.eRP v).symm_apply_apply (Sum.inr ⟨e, hnk, hd'⟩)
    rw [h1] at hrv; cases hrv
  · rename_i e₀ hnk₀ hd₀ hrv
    have h1 := (R.eRP v).symm_apply_apply (Sum.inr ⟨e, hnk, hd'⟩)
    rw [h1] at hrv; injection hrv with h2; cases h2; congr 1

private noncomputable def origPortInv_edgeT (v : Fin R.H) (x : Fin R.μ → Bool) :
    (eT : R.EdgeT) →
      (R.dstT eT = R.origSlot v) →
      Fin (R.widthT eT (xorVec x (R.shiftT eT))) → R.PortIn v x
  | Sum.inl ⟨e, _⟩, hd', b =>
    have hde : R.dst e = v := R.origHost.injective (congrArg Sigma.fst hd')
    Sum.inr ⟨e, hde, b⟩
  | Sum.inr (Sum.inl _), hd', _ =>
    False.elim (R.origSlot_ne_relaySlot _ _ _ _ hd'.symm)
  | Sum.inr (Sum.inr ⟨u, j, s'⟩), hd', b =>
    have hj0 : j.1 = 0 := by
      by_contra hne; dsimp only [dstT] at hd'; rw [dif_neg hne] at hd'
      exact R.origSlot_ne_relaySlot _ _ _ _ hd'.symm
    have hu : u = v := by
      dsimp only [dstT] at hd'; rw [dif_pos hj0] at hd'
      exact R.origHost.injective (congrArg Sigma.fst hd')
    have hpos : 0 < R.treeSz v := by rw [← hu]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
    let root : Fin (R.treeSz v) := ⟨0, hpos⟩
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree root
    have hwb : R.widthT (Sum.inr (Sum.inr ⟨u, j, s'⟩)) (xorVec x (R.shiftT (Sum.inr (Sum.inr ⟨u, j, s'⟩)))) =
        sliceCount (R.nodeOff v root x) (R.nodeSubW v root x) R.S_split s' := by
      dsimp only [shiftT, widthT]; rw [xorVec_zero]
      subst hu; have hjr : j = root := Fin.ext hj0; subst hjr; rfl
    let t := (sliceTotalEquiv (R.nodeOff v root x) (R.nodeSubW v root x) R.S_split R.hS ⟨s', b.cast hwb⟩).cast
      (R.nodeSubW_root_eq v hpos x)
    R.origPortInv_from_pb v x (dfsRootEquiv (R.dRel v) hd (R.leafW v x) t)

private noncomputable def origPortInv_src_edgeT (v : Fin R.H) (x : Fin R.μ → Bool) :
    (eT : R.EdgeT) → (R.srcT eT = R.origSlot v) → Fin (R.widthT eT x) → R.PortIn v x
  | Sum.inl ⟨e, _⟩, hs, b =>
    have hse : R.src e = v := R.origHost.injective (congrArg Sigma.fst hs)
    Sum.inl ⟨e, hse, b⟩
  | Sum.inr (Sum.inl _), hs, _ =>
    False.elim (R.origSlot_ne_relaySlot _ _ _ _ hs.symm)
  | Sum.inr (Sum.inr _), hs, _ =>
    False.elim (R.origSlot_ne_relaySlot _ _ _ _ hs.symm)

private noncomputable def origPortInv_slot (v : Fin R.H) (x : Fin R.μ → Bool)
    (z : R.PortOut (R.origHost v) ⟨0, by rw [R.numSlots_orig v]; omega⟩ x) :
    R.PortIn v x :=
  match z with
  | Sum.inl ⟨e', hs, b⟩ => R.origPortInv_src_edgeT v x (R.eEdge.symm e') hs b
  | Sum.inr ⟨e', hd', b⟩ => R.origPortInv_edgeT v x (R.eEdge.symm e') hd' b

private lemma origPortInv_slot_inl_eEdge (v : Fin R.H) (x : Fin R.μ → Bool)
    (eT : R.EdgeT) (hs : R.src_out (R.eEdge eT) = ⟨R.origHost v, ⟨0, by rw [R.numSlots_orig v]; omega⟩⟩)
    (b : Fin (R.width_out (R.eEdge eT) x)) :
    R.origPortInv_slot v x (Sum.inl ⟨R.eEdge eT, hs, b⟩) =
      R.origPortInv_src_edgeT v x eT (by rwa [R.src_out_eEdge] at hs)
        (b.cast (R.width_out_eEdge eT x)) := by
  dsimp only [origPortInv_slot]
  have hgen : ∀ (eT' : R.EdgeT) (he : eT' = eT) (h1 : R.srcT eT' = R.origSlot v)
      (b' : Fin (R.widthT eT' x)),
      R.origPortInv_src_edgeT v x eT' h1 b' =
        R.origPortInv_src_edgeT v x eT (by rwa [← he]) (b'.cast (by rw [he])) := by
    intro eT' he _ _; subst he; rfl
  exact hgen _ (R.eEdge.symm_apply_apply eT) _ _

private lemma origPortInv_slot_inr_eEdge (v : Fin R.H) (x : Fin R.μ → Bool)
    (eT : R.EdgeT) (hd' : R.dst_out (R.eEdge eT) = ⟨R.origHost v, ⟨0, by rw [R.numSlots_orig v]; omega⟩⟩)
    (b : Fin (R.width_out (R.eEdge eT) (xorVec x (R.shift_out (R.eEdge eT))))) :
    R.origPortInv_slot v x (Sum.inr ⟨R.eEdge eT, hd', b⟩) =
      R.origPortInv_edgeT v x eT (by rwa [R.dst_out_eEdge] at hd')
        (b.cast (by rw [R.shift_out_eEdge, R.width_out_eEdge])) := by
  dsimp only [origPortInv_slot]
  have hgen : ∀ (eT' : R.EdgeT) (he : eT' = eT) (h1 : R.dstT eT' = R.origSlot v)
      (b' : Fin (R.widthT eT' (xorVec x (R.shiftT eT')))),
      R.origPortInv_edgeT v x eT' h1 b' =
        R.origPortInv_edgeT v x eT (by rwa [← he]) (b'.cast (by rw [he])) := by
    intro eT' he _ _; subst he; rfl
  exact hgen _ (R.eEdge.symm_apply_apply eT) _ _

private lemma origPort_left_inv_slot (v : Fin R.H) (x : Fin R.μ → Bool) (z : R.PortIn v x) :
    R.origPortInv_slot v x (R.origPortTo_slot v x z) = z := by
  rcases z with ⟨e, hs, b⟩ | ⟨e, hd', b⟩
  · dsimp only [origPortTo_slot]
    by_cases hk : R.isKeep e = true
    · rw [dif_pos hk, R.origPortInv_slot_inl_eEdge]; dsimp only [origPortInv_src_edgeT]
      congr 1
    · rw [dif_neg hk, R.origPortInv_slot_inr_eEdge]
      dsimp only [origPortInv_edgeT]
      have hnk : R.isKeep e = false := Bool.eq_false_iff.mpr hk
      have hbw : R.width e x = R.leafW v x (R.eRP v (Sum.inl ⟨e, hnk, hs⟩)) := by
        dsimp only [leafW]; rw [(R.eRP v).symm_apply_apply]
      refine Eq.trans ?_ (R.origPortInv_from_pb_inl v x e hnk hs b hbw)
      congr 1
      rw [sliceTotalEquiv_symm_eq_of_val R.hS]
      swap; · rfl
      have hc : ∀ {a c : ℕ} (h1 : a = c) (h2 : c = a) (y : Fin a), (y.cast h1).cast h2 = y :=
        fun _ _ _ => Fin.ext rfl
      rw [hc, (dfsRootEquiv (R.dRel v) _ (R.leafW v x)).apply_symm_apply]
  · dsimp only [origPortTo_slot]
    by_cases hk : R.isKeep e = true
    · rw [dif_pos hk, R.origPortInv_slot_inr_eEdge]; dsimp only [origPortInv_edgeT]
      congr 1
    · rw [dif_neg hk, R.origPortInv_slot_inr_eEdge]
      dsimp only [origPortInv_edgeT]
      have hnk : R.isKeep e = false := Bool.eq_false_iff.mpr hk
      have hbw : R.width e (xorVec x (R.shift e)) = R.leafW v x (R.eRP v (Sum.inr ⟨e, hnk, hd'⟩)) := by
        dsimp only [leafW]; rw [(R.eRP v).symm_apply_apply]
      refine Eq.trans ?_ (R.origPortInv_from_pb_inr v x e hnk hd' b hbw)
      congr 1
      rw [sliceTotalEquiv_symm_eq_of_val R.hS]
      swap; · rfl
      have hc : ∀ {a c : ℕ} (h1 : a = c) (h2 : c = a) (y : Fin a), (y.cast h1).cast h2 = y :=
        fun _ _ _ => Fin.ext rfl
      rw [hc, (dfsRootEquiv (R.dRel v) _ (R.leafW v x)).apply_symm_apply]

private lemma origPortTo_root_eq (v : Fin R.H) (hpos : 0 < R.treeSz v) (s' : Fin R.S_split)
    (x : Fin R.μ → Bool)
    (hd' : R.dst_out (R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨0, hpos⟩, s'⟩))) =
      ⟨R.origHost v, ⟨0, by rw [R.numSlots_orig v]; omega⟩⟩)
    (b : Fin (R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨0, hpos⟩, s'⟩)))
      (xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨0, hpos⟩, s'⟩)))))))
    (sj : Σ s : Fin R.S_split, Fin (sliceCount (R.nodeOff v ⟨0, hpos⟩ x) (R.nodeSubW v ⟨0, hpos⟩ x) R.S_split s))
    (hsj : sj = ⟨s', b.cast (R.width_tree_dst_sc v ⟨0, hpos⟩ s' x)⟩) :
    (Sum.inr ⟨R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨0, hpos⟩, sj.1⟩)),
      by rw [dst_out_eEdge]; dsimp only [dstT]; rw [dif_pos rfl]; rfl,
      sj.2.cast (R.width_tree_dst_sc v ⟨0, hpos⟩ sj.1 x).symm⟩ :
      R.PortOut (R.origHost v) ⟨0, by rw [R.numSlots_orig v]; omega⟩ x) =
    Sum.inr ⟨R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨0, hpos⟩, s'⟩)), hd', b⟩ := by
  subst hsj; congr 1

private lemma origPort_right_inv_slot (v : Fin R.H) (x : Fin R.μ → Bool)
    (z : R.PortOut (R.origHost v) ⟨0, by rw [R.numSlots_orig v]; omega⟩ x) :
    R.origPortTo_slot v x (R.origPortInv_slot v x z) = z := by
  rcases z with ⟨e', hs, b⟩ | ⟨e', hd', b⟩
  · rcases R.src_eq_origSlot hs with ⟨e, hk, hse, rfl⟩
    rw [R.origPortInv_slot_inl_eEdge]; dsimp only [origPortInv_src_edgeT, origPortTo_slot]
    rw [dif_pos hk]
    congr 1
  · rcases R.dst_eq_origSlot hd' with ⟨e, hk, hde, rfl⟩ | ⟨hpos, s', rfl⟩
    · rw [R.origPortInv_slot_inr_eEdge]; dsimp only [origPortInv_edgeT, origPortTo_slot]
      rw [dif_pos hk]
      congr 1
    · rw [R.origPortInv_slot_inr_eEdge]; dsimp only [origPortInv_edgeT, origPortInv_from_pb]
      let root : Fin (R.treeSz v) := ⟨0, hpos⟩
      have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree root
      let t0 := sliceTotalEquiv (R.nodeOff v root x) (R.nodeSubW v root x) R.S_split R.hS
        ⟨s', b.cast (R.width_tree_dst_sc v root s' x)⟩
      let pb := dfsRootEquiv (R.dRel v) hd (R.leafW v x) (t0.cast (R.nodeSubW_root_eq v hpos x))
      split
      · rename_i e hnk hs hrv
        dsimp only [origPortTo_slot]; rw [dif_neg (by rw [hnk]; decide)]
        have hpeq : R.eRP v (Sum.inl ⟨e, hnk, hs⟩) = pb.1 := by
          have h1 := congrArg (R.eRP v) hrv.symm
          rw [(R.eRP v).apply_symm_apply] at h1
          exact h1.trans (congrArg (fun z => (dfsRootEquiv (R.dRel v) hd (R.leafW v x) z).1)
            (Fin.ext (by dsimp only [Fin.val_cast, t0]; congr 2)))
        have hpb_eq : ∀ (ba : Fin (R.leafW v x (R.eRP v (Sum.inl ⟨e, hnk, hs⟩)))),
            ba.1 = pb.2.1 →
            (⟨R.eRP v (Sum.inl ⟨e, hnk, hs⟩), ba⟩ : Σ p : Fin (R.dRel v), Fin (R.leafW v x p)) = pb := by
          intro ba hba
          refine Sigma.ext hpeq ?_
          generalize R.eRP v (Sum.inl ⟨e, hnk, hs⟩) = p' at hpeq ba ⊢
          subst hpeq; exact heq_of_eq (Fin.ext hba)
        have hba_eq : ∀ (ba : Fin (R.leafW v x (R.eRP v (Sum.inl ⟨e, hnk, hs⟩)))),
            ba.1 = pb.2.1 →
            (sliceTotalEquiv (R.nodeOff v root x) (R.nodeSubW v root x) R.S_split R.hS).symm
              (((dfsRootEquiv (R.dRel v) hd (R.leafW v x)).symm
                ⟨R.eRP v (Sum.inl ⟨e, hnk, hs⟩), ba⟩).cast (R.nodeSubW_root_eq v root.2 x).symm) =
              ⟨s', b.cast (R.width_tree_dst_sc v root s' x)⟩ := by
          intro ba hba
          rw [hpb_eq ba hba, (dfsRootEquiv (R.dRel v) hd (R.leafW v x)).symm_apply_apply]
          have hc : (t0.cast (R.nodeSubW_root_eq v hpos x)).cast (R.nodeSubW_root_eq v root.2 x).symm = t0 := Fin.ext rfl
          rw [hc]; exact (sliceTotalEquiv _ _ R.S_split R.hS).symm_apply_apply _
        refine R.origPortTo_root_eq v hpos s' x hd' b _ (hba_eq _ ?_)
        dsimp only [Fin.val_cast, pb, t0, root]
        exact congrArg (fun z : Σ p : Fin (R.dRel v), Fin (R.leafW v x p) => z.2.1)
          (congrArg (dfsRootEquiv (R.dRel v) hd (R.leafW v x))
            (Fin.ext (by dsimp only [Fin.val_cast]; congr 2)))
      · rename_i e hnk hde hrv
        dsimp only [origPortTo_slot]; rw [dif_neg (by rw [hnk]; decide)]
        have hpeq : R.eRP v (Sum.inr ⟨e, hnk, hde⟩) = pb.1 := by
          have h1 := congrArg (R.eRP v) hrv.symm
          rw [(R.eRP v).apply_symm_apply] at h1
          exact h1.trans (congrArg (fun z => (dfsRootEquiv (R.dRel v) hd (R.leafW v x) z).1)
            (Fin.ext (by dsimp only [Fin.val_cast, t0]; congr 2)))
        have hpb_eq : ∀ (ba : Fin (R.leafW v x (R.eRP v (Sum.inr ⟨e, hnk, hde⟩)))),
            ba.1 = pb.2.1 →
            (⟨R.eRP v (Sum.inr ⟨e, hnk, hde⟩), ba⟩ : Σ p : Fin (R.dRel v), Fin (R.leafW v x p)) = pb := by
          intro ba hba
          refine Sigma.ext hpeq ?_
          generalize R.eRP v (Sum.inr ⟨e, hnk, hde⟩) = p' at hpeq ba ⊢
          subst hpeq; exact heq_of_eq (Fin.ext hba)
        have hba_eq : ∀ (ba : Fin (R.leafW v x (R.eRP v (Sum.inr ⟨e, hnk, hde⟩)))),
            ba.1 = pb.2.1 →
            (sliceTotalEquiv (R.nodeOff v root x) (R.nodeSubW v root x) R.S_split R.hS).symm
              (((dfsRootEquiv (R.dRel v) hd (R.leafW v x)).symm
                ⟨R.eRP v (Sum.inr ⟨e, hnk, hde⟩), ba⟩).cast (R.nodeSubW_root_eq v root.2 x).symm) =
              ⟨s', b.cast (R.width_tree_dst_sc v root s' x)⟩ := by
          intro ba hba
          rw [hpb_eq ba hba, (dfsRootEquiv (R.dRel v) hd (R.leafW v x)).symm_apply_apply]
          have hc : (t0.cast (R.nodeSubW_root_eq v hpos x)).cast (R.nodeSubW_root_eq v root.2 x).symm = t0 := Fin.ext rfl
          rw [hc]; exact (sliceTotalEquiv _ _ R.S_split R.hS).symm_apply_apply _
        refine R.origPortTo_root_eq v hpos s' x hd' b _ (hba_eq _ ?_)
        dsimp only [Fin.val_cast, pb, t0, root]
        exact congrArg (fun z : Σ p : Fin (R.dRel v), Fin (R.leafW v x p) => z.2.1)
          (congrArg (dfsRootEquiv (R.dRel v) hd (R.leafW v x))
            (Fin.ext (by dsimp only [Fin.val_cast]; congr 2)))

private noncomputable def origPortEquiv_slot (v : Fin R.H) (x : Fin R.μ → Bool) :
    R.PortIn v x ≃ R.PortOut (R.origHost v) ⟨0, by rw [R.numSlots_orig v]; omega⟩ x :=
  ⟨R.origPortTo_slot v x, R.origPortInv_slot v x,
   R.origPort_left_inv_slot v x, R.origPort_right_inv_slot v x⟩

private noncomputable def origPortEquiv (v : Fin R.H) (s : Fin (R.numSlots (R.origHost v)))
    (x : Fin R.μ → Bool) :
    R.PortIn v x ≃ R.PortOut (R.origHost v) s x :=
  have hs0 : s = ⟨0, by rw [R.numSlots_orig v]; omega⟩ := by
    ext; have := s.2; have := R.numSlots_orig v; omega
  (R.origPortEquiv_slot v x).trans (Equiv.cast (by rw [hs0]))

/-! #### Assignment Lifting, Extraction, and Exact Evaluation Preservation -/

private abbrev AssignIn := (e : Fin R.E) → (x : Fin R.μ → Bool) → Fin (R.width e x) → Bool
private abbrev AssignOut := (e' : Fin R.E_out) → (x : Fin R.μ → Bool) → Fin (R.width_out e' x) → Bool

private noncomputable def leafBit (assign : R.AssignIn) (v : Fin R.H) (x : Fin R.μ → Bool)
    (p : Fin (R.dRel v)) (b : Fin (R.leafW v x p)) : Bool :=
  match hrv : (R.eRP v).symm p with
  | Sum.inl ⟨e, _, _⟩ => assign e x (b.cast (by dsimp only [leafW]; rw [hrv]))
  | Sum.inr ⟨e, _, _⟩ => assign e (xorVec x (R.shift e)) (b.cast (by dsimp only [leafW]; rw [hrv]))

private lemma leafBit_congr (assign : R.AssignIn) (v : Fin R.H) (x : Fin R.μ → Bool)
    {pb₁ pb₂ : Σ p : Fin (R.dRel v), Fin (R.leafW v x p)} (h : pb₁ = pb₂) :
    R.leafBit assign v x pb₁.1 pb₁.2 = R.leafBit assign v x pb₂.1 pb₂.2 := by
  subst h; rfl

private noncomputable def treeBit (assign : R.AssignIn) (v : Fin R.H) (i : Fin (R.treeSz v))
    (x : Fin R.μ → Bool) (t : Fin (R.nodeSubW v i x)) : Bool :=
  have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
  have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
  let pb := dfsBitPos (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) (by have := i.2; omega) t
  R.leafBit assign v x pb.1 pb.2

private noncomputable def liftAssignT (assign : R.AssignIn) :
    (eT : R.EdgeT) → (x : Fin R.μ → Bool) → Fin (R.widthT eT x) → Bool
  | Sum.inl ⟨e, _⟩, x, b => assign e x b
  | Sum.inr (Sum.inl ⟨e, hnk, s₁, s₂⟩), x, b =>
      if h : s₂ = R.leafDelta e hnk x s₁ then
        let wEq : R.widthT (Sum.inr (Sum.inl ⟨e, hnk, s₁, s₂⟩)) x =
            sliceCount (R.nodeOff (R.src e) (R.srcLeaf e hnk) x) (R.width e x) R.S_split s₁ := by
          dsimp only [widthT]; rw [if_pos h]; dsimp only [nodeSliceW]; rw [R.nodeSubW_srcLeaf]
        assign e x (sliceEquiv (R.nodeOff (R.src e) (R.srcLeaf e hnk) x) (R.width e x) R.S_split s₁
          (b.cast wEq)).1
      else False.elim (by dsimp only [widthT] at b; rw [if_neg h] at b; exact Fin.elim0 b)
  | Sum.inr (Sum.inr ⟨v, i, s⟩), x, b =>
      R.treeBit assign v i x (sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s b).1

private noncomputable def liftAssign (assign : R.AssignIn) : R.AssignOut := fun e' x b =>
  R.liftAssignT assign (R.eEdge.symm e') x b

private lemma liftAssign_eEdge (assign : R.AssignIn) (eT : R.EdgeT) (x : Fin R.μ → Bool)
    (b : Fin (R.width_out (R.eEdge eT) x)) :
    R.liftAssign assign (R.eEdge eT) x b =
      R.liftAssignT assign eT x (b.cast (R.width_out_eEdge eT x)) := by
  dsimp only [liftAssign]
  have hgen : ∀ (eT' : R.EdgeT) (heq : eT' = eT) (b' : Fin (R.widthT eT' x)),
      R.liftAssignT assign eT' x b' = R.liftAssignT assign eT x (b'.cast (by rw [heq])) := by
    intro eT' heq b'; subst heq; rfl
  exact hgen _ (R.eEdge.symm_apply_apply eT) b

private noncomputable def extractAssign (assign' : R.AssignOut) : R.AssignIn := fun e x b =>
  if hk : R.isKeep e = true then
    assign' (R.eEdge (Sum.inl ⟨e, hk⟩)) x (b.cast (R.width_out_eEdge _ x).symm)
  else
    have hnk : R.isKeep e = false := Bool.eq_false_iff.mpr hk
    let off := R.nodeOff (R.src e) (R.srcLeaf e hnk) x
    let s₁ : Fin R.S_split := ⟨(off + b.1) % R.S_split, Nat.mod_lt _ (by have := R.hS; omega)⟩
    let j := (sliceEquiv off (R.width e x) R.S_split s₁).symm ⟨b, rfl⟩
    let e' := R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s₁, R.leafDelta e hnk x s₁⟩))
    have hw : sliceCount off (R.width e x) R.S_split s₁ = R.width_out e' x := by
      rw [width_out_eEdge]; dsimp only [widthT]; rw [if_pos rfl]
      dsimp only [nodeSliceW, off]; rw [R.nodeSubW_srcLeaf]
    assign' e' x (j.cast hw)

private lemma extractAssign_liftAssign (assign : R.AssignIn) :
    R.extractAssign (R.liftAssign assign) = assign := by
  funext e x b
  dsimp only [extractAssign]
  split_ifs with hk
  · rw [R.liftAssign_eEdge]; rfl
  · rw [R.liftAssign_eEdge]; dsimp only [liftAssignT]; rw [dif_pos rfl]
    have hnk : R.isKeep e = false := Bool.eq_false_iff.mpr hk
    let off := R.nodeOff (R.src e) (R.srcLeaf e hnk) x
    let s₁ : Fin R.S_split := ⟨(off + b.1) % R.S_split, Nat.mod_lt _ (by have := R.hS; omega)⟩
    let j := (sliceEquiv off (R.width e x) R.S_split s₁).symm ⟨b, rfl⟩
    have hc : ∀ (a c : ℕ) (h1 : sliceCount off (R.width e x) R.S_split s₁ = a)
        (h2 : a = c) (h3 : c = sliceCount off (R.width e x) R.S_split s₁),
        ((j.cast h1).cast h2).cast h3 = j := fun _ _ _ _ _ => Fin.ext rfl
    congr 1
    rw [hc]
    exact congrArg Subtype.val ((sliceEquiv off (R.width e x) R.S_split s₁).apply_symm_apply ⟨b, rfl⟩)

private noncomputable def readPortOut (assign' : R.AssignOut) {h : Fin R.H_out}
    {s : Fin (R.numSlots h)} {x : Fin R.μ → Bool} (p : R.PortOut h s x) : Bool :=
  match p with
  | Sum.inl ⟨e', _, b⟩ => assign' e' x b
  | Sum.inr ⟨e', _, b⟩ => assign' e' (xorVec x (R.shift_out e')) b

private lemma readPortOut_inr_eq (assign' : R.AssignOut) {h : Fin R.H_out} {s : Fin (R.numSlots h)}
    {x y : Fin R.μ → Bool} {e' : Fin R.E_out} (hd' : R.dst_out e' = ⟨h, s⟩)
    (b : Fin (R.width_out e' (xorVec x (R.shift_out e'))))
    (hy : xorVec x (R.shift_out e') = y) :
    R.readPortOut assign' (Sum.inr ⟨e', hd', b⟩) = assign' e' y (b.cast (by rw [hy])) := by
  dsimp only [readPortOut]
  generalize xorVec x (R.shift_out e') = z at hy b ⊢
  subst hy; rfl

private def ValidRelayNode (assign' : R.AssignOut) (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool) : Prop :=
  let wL := R.relWL_node v i s x
  let wR := R.relWR_node v i s x
  let y := fun q : Fin (2 * (wL + wR)) => R.readPortOut assign' (R.relPortTo_node v i s x q)
  (∀ j : Fin wL,
    y ⟨j.1, by omega⟩ = y ⟨wL + wR + j.1, by omega⟩) ∧
  (∀ j : Fin wR,
    y ⟨wL + j.1, by omega⟩ = y ⟨2 * wL + wR + j.1, by omega⟩)

private lemma relaySplitTab_eq_one_iff (K : Type) [Field K] (assign' : R.AssignOut)
    (v : Fin R.H) (i : Fin (R.treeSz v)) (s : Fin R.S_split) (x : Fin R.μ → Bool)
    (hh : R.relayHost v i ∉ Set.range R.origHost) :
    let hs := s.cast (R.numSlots_relay v i).symm
    relaySplitTab K 0 (R.relWL (R.relayHost v i) hh hs x) (R.relWR (R.relayHost v i) hh hs x)
      (fun q => R.readPortOut assign' (R.relPortEquiv (R.relayHost v i) hh hs x q)) =
    if R.ValidRelayNode assign' v i s x then (1 : K) else 0 := by
  intro hs
  have hWL := R.relWL_relay v i s x hh
  have hWR := R.relWR_relay v i s x hh
  rw [relaySplitTab_zero_eq]
  apply if_congr _ rfl rfl
  have hq : ∀ q, R.readPortOut assign' (R.relPortEquiv (R.relayHost v i) hh hs x q) =
      R.readPortOut assign' (R.relPortTo_node v i s x (q.cast (by rw [hWL, hWR]))) :=
    fun q => congrArg (R.readPortOut assign') (R.relPortEquiv_relay_eq v i s x hh q)
  simp_rw [hq]
  have hgen : ∀ (a b a' b' : ℕ) (ha : a = a') (hb : b = b')
      (f : Fin (2 * (a' + b')) → Bool),
      ((∀ j : Fin a, f ((⟨j.1, by omega⟩ : Fin (2 * (a + b))).cast (by rw [ha, hb])) =
          f ((⟨a + b + j.1, by omega⟩ : Fin (2 * (a + b))).cast (by rw [ha, hb]))) ∧
       (∀ j : Fin b, f ((⟨a + j.1, by omega⟩ : Fin (2 * (a + b))).cast (by rw [ha, hb])) =
          f ((⟨2 * a + b + j.1, by omega⟩ : Fin (2 * (a + b))).cast (by rw [ha, hb])))) ↔
      ((∀ j : Fin a', f ⟨j.1, by omega⟩ = f ⟨a' + b' + j.1, by omega⟩) ∧
       (∀ j : Fin b', f ⟨a' + j.1, by omega⟩ = f ⟨2 * a' + b' + j.1, by omega⟩)) := by
    intro a b a' b' ha hb f; subst ha; subst hb; rfl
  dsimp only [ValidRelayNode]
  exact hgen _ _ _ _ hWL hWR (fun q => R.readPortOut assign' (R.relPortTo_node v i s x q))

private lemma valid_liftAssign (assign : R.AssignIn) (v : Fin R.H) (i : Fin (R.treeSz v))
    (s : Fin R.S_split) (x : Fin R.μ → Bool) :
    R.ValidRelayNode (R.liftAssign assign) v i s x := by
  dsimp only [ValidRelayNode]
  by_cases hint : i.1 + 1 < R.dRel v
  · have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    let iL : Fin (R.treeSz v) := ⟨2 * (i.1 + 1) - 1, by omega⟩
    let iR : Fin (R.treeSz v) := ⟨2 * (i.1 + 1), by omega⟩
    have hwL : R.relWL_node v i s x = R.nodeSliceW v iL s x := by dsimp only [relWL_node]; rw [dif_pos hint]
    have hwR : R.relWR_node v i s x = R.nodeSliceW v iR s x := by dsimp only [relWR_node]; rw [dif_pos hint]
    have htot := R.relWL_add_relWR_node v i s x
    have hL : iL.1 + 1 = 2 * (i.1 + 1) := by dsimp [iL]; omega
    have hsub : R.nodeSubW v i x = R.nodeSubW v iL x + R.nodeSubW v iR x := by
      dsimp only [nodeSubW]
      rw [subWNode_split (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) hint,
          subWNode_congr (R.dRel v) hd (R.leafW v x) (by omega) (by omega) (by omega) (by dsimp [iL]; omega) hL.symm]
    have hoffL : R.nodeOff v iL x = R.nodeOff v i x := by
      dsimp only [nodeOff]
      rw [offNode_congr (R.dRel v) hd (R.leafW v x) (by omega) (by dsimp [iL]; omega) (by omega) (by omega) hL,
          offNode_left (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) hint]
    have hoffR : R.nodeOff v iR x = R.nodeOff v i x + R.nodeSubW v iL x := by
      dsimp only [nodeOff, nodeSubW]
      rw [offNode_right (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) hint,
          subWNode_congr (R.dRel v) hd (R.leafW v x) (by omega) (by omega) (by omega) (by dsimp [iL]; omega) hL.symm]
    have hshTree : ∀ (j : Fin (R.treeSz v)),
        xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨v, j, s⟩)))) = x :=
      fun _ => by rw [shift_out_eEdge]; exact xorVec_zero x
    constructor
    · intro j
      have hj2 := j.2
      dsimp only [relPortTo_node]
      rw [dif_pos hint, dif_pos hint, dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
      rw [R.readPortOut_inr_eq _ _ _ (hshTree _)]
      dsimp only [readPortOut]
      rw [R.liftAssign_eEdge, R.liftAssign_eEdge]
      dsimp only [liftAssignT, treeBit]
      have hjL : j.1 < sliceCount (R.nodeOff v i x) (R.nodeSubW v iL x) R.S_split s :=
        lt_of_lt_of_eq j.2 (by rw [hwL]; dsimp only [nodeSliceW]; rw [hoffL])
      have hidx := sliceEquiv_add (R.nodeOff v i x) (R.nodeSubW v iL x) (R.nodeSubW v iR x) R.S_split s
        ⟨j.1, by rw [← hsub]; change j.1 < R.nodeSliceW v i s x; rw [← htot]; omega⟩
      rw [dif_pos hjL] at hidx
      have hpb : ∀ (c₁ : Fin (sliceCount (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s))
          (c₂ : Fin (sliceCount (R.nodeOff v iL x) (R.nodeSubW v iL x) R.S_split s)),
          c₁.1 = j.1 → c₂.1 = j.1 →
          dfsBitPos (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) (by omega)
            (sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s c₁).1 =
          dfsBitPos (R.dRel v) hd (R.leafW v x) (iL.1 + 1) (by omega) (by omega)
            (sliceEquiv (R.nodeOff v iL x) (R.nodeSubW v iL x) R.S_split s c₂).1 := by
        intro c₁ c₂ hc1 hc2
        have ht_val : (sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s c₁).1.1 =
            (sliceEquiv (R.nodeOff v iL x) (R.nodeSubW v iL x) R.S_split s c₂).1.1 := by
          rw [sliceEquiv_congr rfl hsub c₁ ⟨j.1, by rw [← hsub]; change j.1 < R.nodeSliceW v i s x; rw [← htot]; omega⟩ hc1,
              hidx]
          exact sliceEquiv_congr hoffL.symm rfl _ c₂ hc2.symm
        have ht_lt : (sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s c₁).1.1 <
            subWNode (R.dRel v) hd (R.leafW v x) (2 * (i.1 + 1)) (by omega) (by omega) := by
          rw [ht_val, subWNode_congr (R.dRel v) hd (R.leafW v x) (by omega) (by omega) (by omega) (by dsimp [iL]; omega) hL.symm]
          exact (sliceEquiv (R.nodeOff v iL x) (R.nodeSubW v iL x) R.S_split s c₂).1.2
        rw [dfsBitPos_left (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) hint _ ht_lt]
        exact dfsBitPos_congr (R.dRel v) hd (R.leafW v x) (by omega) (by omega) (by omega) (by dsimp [iL]; omega) hL.symm _ _ ht_val
      exact R.leafBit_congr assign v x (hpb _ _ rfl (by dsimp only [Fin.val_cast]; omega))
    · intro j
      have hj2 := j.2
      dsimp only [relPortTo_node]
      rw [dif_pos hint, dif_pos hint, dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
      rw [R.readPortOut_inr_eq _ _ _ (hshTree _)]
      dsimp only [readPortOut]
      rw [R.liftAssign_eEdge, R.liftAssign_eEdge]
      dsimp only [liftAssignT, treeBit]
      have hjR : ¬ (R.relWL_node v i s x + j.1 < sliceCount (R.nodeOff v i x) (R.nodeSubW v iL x) R.S_split s) := by
        rw [hwL]; dsimp only [nodeSliceW]; rw [hoffL]; omega
      have hidx := sliceEquiv_add (R.nodeOff v i x) (R.nodeSubW v iL x) (R.nodeSubW v iR x) R.S_split s
        ⟨R.relWL_node v i s x + j.1, by rw [← hsub]; change _ < R.nodeSliceW v i s x; rw [← htot]; omega⟩
      rw [dif_neg hjR] at hidx
      have hsubL_eq : R.nodeSubW v iL x =
          subWNode (R.dRel v) hd (R.leafW v x) (2 * (i.1 + 1)) (by omega) (by omega) :=
        subWNode_congr (R.dRel v) hd (R.leafW v x) (by omega) (by dsimp [iL]; omega) (by omega) (by omega) hL
      have hpb : ∀ (c₁ : Fin (sliceCount (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s))
          (c₂ : Fin (sliceCount (R.nodeOff v iR x) (R.nodeSubW v iR x) R.S_split s)),
          c₁.1 = R.relWL_node v i s x + j.1 → c₂.1 = j.1 →
          dfsBitPos (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) (by omega)
            (sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s c₁).1 =
          dfsBitPos (R.dRel v) hd (R.leafW v x) (iR.1 + 1) (by omega) (by omega)
            (sliceEquiv (R.nodeOff v iR x) (R.nodeSubW v iR x) R.S_split s c₂).1 := by
        intro c₁ c₂ hc1 hc2
        have ht_val : (sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s c₁).1.1 =
            R.nodeSubW v iL x + (sliceEquiv (R.nodeOff v iR x) (R.nodeSubW v iR x) R.S_split s c₂).1.1 := by
          rw [sliceEquiv_congr rfl hsub c₁ ⟨R.relWL_node v i s x + j.1, by
                rw [← hsub]; change _ < R.nodeSliceW v i s x; rw [← htot]; omega⟩ hc1, hidx]
          congr 1
          refine sliceEquiv_congr hoffR.symm rfl _ c₂ ?_
          have h1 : sliceCount (R.nodeOff v i x) (R.nodeSubW v iL x) R.S_split s = R.relWL_node v i s x := by
            rw [hwL]; dsimp only [nodeSliceW]; rw [hoffL]
          dsimp only; omega
        have ht_ge : ¬ (sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s c₁).1.1 <
            subWNode (R.dRel v) hd (R.leafW v x) (2 * (i.1 + 1)) (by omega) (by omega) := by
          rw [ht_val, hsubL_eq]; omega
        rw [dfsBitPos_right (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) hint _ ht_ge]
        congr 1; apply Fin.ext; dsimp only; rw [ht_val, hsubL_eq, Nat.add_sub_cancel_left]
      exact R.leafBit_congr assign v x (hpb _ _ rfl (by dsimp only [Fin.val_cast]; omega))
  · have hwL : R.relWL_node v i s x = R.nodeSliceW v i s x := by dsimp only [relWL_node]; rw [dif_neg hint]
    have hwR : R.relWR_node v i s x = 0 := by dsimp only [relWR_node]; rw [dif_neg hint]
    have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
    have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
    let p : Fin (R.dRel v) := ⟨i.1 + 1 - R.dRel v, by have := i.2; omega⟩
    have hip : i.1 + 1 = R.dRel v + p.1 := by dsimp [p]; omega
    constructor
    · intro j
      have hj : j.1 < R.nodeSliceW v i s x := by rw [← hwL]; exact j.2
      dsimp only [relPortTo_node]
      rw [dif_neg hint, dif_neg hint]
      have hgen : ∀ (rp : R.RP v) (hrv : (R.eRP v).symm p = rp),
          R.readPortOut (R.liftAssign assign) (R.relPortTo_leaf v i s x hint rp hrv ⟨j.1, by omega⟩) =
          R.readPortOut (R.liftAssign assign) (R.relPortTo_leaf v i s x hint rp hrv
            ⟨R.relWL_node v i s x + R.relWR_node v i s x + j.1, by omega⟩) := by
        rintro (⟨e, hnk, hs_e⟩ | ⟨e, hnk, hd_e⟩) hrv
        · dsimp only [relPortTo_leaf]
          rw [dif_pos hj, dif_neg (by omega)]
          dsimp only [readPortOut]
          rw [R.liftAssign_eEdge, R.liftAssign_eEdge]
          dsimp only [liftAssignT, treeBit]
          rw [dif_pos rfl]
          have hpb : ∀ (c : Fin (sliceCount (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s)),
              dfsBitPos (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) (by omega)
                (sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s c).1 =
              ⟨p, ((sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s c).1).cast (by
                dsimp only [nodeSubW]
                rw [subWNode_congr (R.dRel v) hd (R.leafW v x) (by omega) (by omega) (by omega) (by omega) hip]
                exact subWNode_leaf _ _ _ p)⟩ := fun c => by
            rw [dfsBitPos_congr (R.dRel v) hd (R.leafW v x) (by omega) (by omega) (by omega) (by omega) hip _
              (((sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s c).1).cast
                (subWNode_congr (R.dRel v) hd (R.leafW v x) (by omega) (by omega) (by omega) (by omega) hip)) rfl]
            rw [dfsBitPos_leaf]; rfl
          dsimp only [widthT, nodeSliceW]
          rw [R.leafBit_congr assign v x (hpb _)]; dsimp only [leafBit]
          rcases R.relaySlot_inj (congrFun (R.leaf_src_eq hint hrv) s) with ⟨hv, hi_eq, _⟩
          have hoff_eq : R.nodeOff v i x = R.nodeOff (R.src e) (R.srcLeaf e hnk) x := by
            subst hv; have hi' := eq_of_heq hi_eq; subst hi'; rfl
          have hsub_eq : R.nodeSubW v i x = R.width e x := by
            subst hv; have hi' := eq_of_heq hi_eq; subst hi'; exact R.nodeSubW_srcLeaf e hnk x
          split
          · rename_i e' hnk' hs' hrv'
            rw [hrv] at hrv'; injection hrv' with h2; cases h2
            congr 1; apply Fin.ext; dsimp only [Fin.val_cast]
            exact sliceEquiv_congr hoff_eq hsub_eq _ _
              (by
                change j.1 = R.relWL_node v i s x + R.relWR_node v i s x + j.1 -
                  sliceCount (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s
                have hwL' : R.relWL_node v i s x =
                    sliceCount (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s := hwL
                omega)
          · rename_i _ _ _ hrv'; rw [hrv] at hrv'; cases hrv'
        · dsimp only [relPortTo_leaf]
          rw [dif_pos hj, dif_neg (by omega)]
          have hsh_lf : xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, R.leafDeltaInv e hnk x s, s⟩)))) =
              xorVec x (R.shift e) := by rw [shift_out_eEdge]; rfl
          rw [R.readPortOut_inr_eq _ _ _ hsh_lf]
          dsimp only [readPortOut]
          rw [R.liftAssign_eEdge, R.liftAssign_eEdge]
          dsimp only [liftAssignT, treeBit]
          rw [dif_pos (R.leafDelta_leafDeltaInv e hnk x s).symm]
          have hpb : ∀ (c : Fin (sliceCount (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s)),
              dfsBitPos (R.dRel v) hd (R.leafW v x) (i.1 + 1) (by omega) (by omega)
                (sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s c).1 =
              ⟨p, ((sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s c).1).cast (by
                dsimp only [nodeSubW]
                rw [subWNode_congr (R.dRel v) hd (R.leafW v x) (by omega) (by omega) (by omega) (by omega) hip]
                exact subWNode_leaf _ _ _ p)⟩ := fun c => by
            rw [dfsBitPos_congr (R.dRel v) hd (R.leafW v x) (by omega) (by omega) (by omega) (by omega) hip _
              (((sliceEquiv (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s c).1).cast
                (subWNode_congr (R.dRel v) hd (R.leafW v x) (by omega) (by omega) (by omega) (by omega) hip)) rfl]
            rw [dfsBitPos_leaf]; rfl
          dsimp only [widthT, nodeSliceW]
          rw [R.leafBit_congr assign v x (hpb _)]; dsimp only [leafBit]
          rcases R.relaySlot_inj (congrFun (R.leaf_dst_eq hint hrv) s) with ⟨hv, hi_eq, _⟩
          have hoff_eq : R.nodeOff v i x = R.nodeOff (R.dst e) (R.dstLeaf e hnk) x := by
            subst hv; have hi' := eq_of_heq hi_eq; subst hi'; rfl
          have hsub_eq : R.nodeSubW v i x = R.width e (xorVec x (R.shift e)) := by
            subst hv; have hi' := eq_of_heq hi_eq; subst hi'
            have := R.nodeSubW_dstLeaf e hnk (xorVec x (R.shift e)); rwa [xorVec_invol] at this
          have hsh := sliceEquiv_shift_val
            (R.nodeOff (R.dst e) (R.dstLeaf e hnk) x)
            (R.nodeOff (R.src e) (R.srcLeaf e hnk) (xorVec x (R.shift e)))
            (R.width e (xorVec x (R.shift e))) R.S_split R.hS s
            ((⟨j.1, hj⟩ : Fin (R.nodeSliceW v i s x)).cast (by dsimp only [nodeSliceW]; rw [hoff_eq, hsub_eq]))
          split
          · rename_i _ _ _ hrv'; rw [hrv] at hrv'; cases hrv'
          · rename_i e' hnk' hd' hrv'
            rw [hrv] at hrv'; injection hrv' with h2; cases h2
            congr 1; apply Fin.ext; dsimp only [Fin.val_cast]
            exact (sliceEquiv_congr hoff_eq hsub_eq _
              ((⟨j.1, hj⟩ : Fin (R.nodeSliceW v i s x)).cast (by dsimp only [nodeSliceW]; rw [hoff_eq, hsub_eq])) rfl).trans
              ((congrArg Fin.val hsh).symm.trans (sliceEquiv_congr rfl rfl _ _
                (by
                  change j.1 = R.relWL_node v i s x + R.relWR_node v i s x + j.1 -
                    sliceCount (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s
                  have hwL' : R.relWL_node v i s x =
                      sliceCount (R.nodeOff v i x) (R.nodeSubW v i x) R.S_split s := hwL
                  omega)))
      exact hgen _ rfl
    · intro j; exfalso; have := j.2; omega

private lemma liftAssign_extractAssign_leaf (assign' : R.AssignOut)
    (e : Fin R.E) (hnk : R.isKeep e = false) (s₁ s₂ : Fin R.S_split)
    (y : Fin R.μ → Bool)
    (c : Fin (R.width_out (R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s₁, s₂⟩))) y)) :
    R.liftAssign (R.extractAssign assign') (R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s₁, s₂⟩))) y c =
      assign' (R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s₁, s₂⟩))) y c := by
  rw [R.liftAssign_eEdge]; dsimp only [liftAssignT]
  by_cases h : s₂ = R.leafDelta e hnk y s₁
  · rw [dif_pos h]; dsimp only [extractAssign]; rw [dif_neg (by rw [hnk]; decide)]
    have hwEq : R.width_out (R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s₁, s₂⟩))) y =
        sliceCount (R.nodeOff (R.src e) (R.srcLeaf e hnk) y) (R.width e y) R.S_split s₁ := by
      rw [R.width_out_eEdge]; dsimp only [widthT]; rw [if_pos h]; dsimp only [nodeSliceW]; rw [R.nodeSubW_srcLeaf]
    have hs1 : (⟨(R.nodeOff (R.src e) (R.srcLeaf e hnk) y +
        (sliceEquiv (R.nodeOff (R.src e) (R.srcLeaf e hnk) y) (R.width e y) R.S_split s₁
          (c.cast hwEq)).1.1) % R.S_split, Nat.mod_lt _ (by have := R.hS; omega)⟩ : Fin R.S_split) = s₁ :=
      Fin.ext (sliceEquiv _ _ R.S_split s₁ _).2
    subst h
    have hgen : ∀ (s' : Fin R.S_split) (hs' : s' = s₁)
        (h1 : (R.nodeOff (R.src e) (R.srcLeaf e hnk) y +
          (sliceEquiv (R.nodeOff (R.src e) (R.srcLeaf e hnk) y) (R.width e y) R.S_split s₁
            (c.cast hwEq)).1.1) % R.S_split = s'.1)
        (hw' : sliceCount (R.nodeOff (R.src e) (R.srcLeaf e hnk) y) (R.width e y) R.S_split s' =
          R.width_out (R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s', R.leafDelta e hnk y s'⟩))) y),
        assign' (R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s', R.leafDelta e hnk y s'⟩))) y
          (((sliceEquiv (R.nodeOff (R.src e) (R.srcLeaf e hnk) y) (R.width e y) R.S_split s').symm
            ⟨(sliceEquiv (R.nodeOff (R.src e) (R.srcLeaf e hnk) y) (R.width e y) R.S_split s₁
              (c.cast hwEq)).1, h1⟩).cast hw') =
        assign' (R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s₁, R.leafDelta e hnk y s₁⟩))) y c := by
      intro s' hs' _ _; subst hs'
      congr 1; apply Fin.ext; dsimp only [Fin.val_cast]
      exact congrArg Fin.val ((sliceEquiv _ (R.width e y) R.S_split s').symm_apply_apply (c.cast hwEq))
    exact hgen _ hs1 rfl _
  · exfalso
    have h0 : R.width_out (R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, s₁, s₂⟩))) y = 0 := by
      rw [R.width_out_eEdge]; dsimp only [widthT]; rw [if_neg h]
    exact Nat.not_lt_zero c.1 (lt_of_lt_of_eq c.2 h0)

private lemma liftAssign_extractAssign_of_valid (assign' : R.AssignOut)
    (hvalid : ∀ v i s x, R.ValidRelayNode assign' v i s x) :
    R.liftAssign (R.extractAssign assign') = assign' := by
  have htree : ∀ (v : Fin R.H) (k : ℕ) (i : Fin (R.treeSz v))
      (hk : 2 * R.dRel v - (i.1 + 1) = k) (s : Fin R.S_split) (x : Fin R.μ → Bool)
      (b : Fin (R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))) x)),
      R.liftAssign (R.extractAssign assign') (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))) x b =
        assign' (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))) x b := by
    intro v k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hk s x b
      have hval := hvalid v i s x
      have hlift := R.valid_liftAssign (R.extractAssign assign') v i s x
      by_cases hint : i.1 + 1 < R.dRel v
      · have hd : 1 ≤ R.dRel v := R.dRel_pos_of_tree i
        have htsz : R.treeSz v = 2 * R.dRel v - 1 := R.treeSz_eq_of_pos hd
        let iL : Fin (R.treeSz v) := ⟨2 * (i.1 + 1) - 1, by omega⟩
        let iR : Fin (R.treeSz v) := ⟨2 * (i.1 + 1), by omega⟩
        have htot := R.relWL_add_relWR_node v i s x
        have hwb : R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))) x = R.nodeSliceW v i s x :=
          R.width_out_eEdge _ x
        have hshTree : ∀ (j : Fin (R.treeSz v)),
            xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨v, j, s⟩)))) = x :=
          fun _ => by rw [shift_out_eEdge]; exact xorVec_zero x
        by_cases hjb : b.1 < R.relWL_node v i s x
        · have h1 := hval.1 ⟨b.1, hjb⟩
          have h2 := hlift.1 ⟨b.1, hjb⟩
          dsimp only [relPortTo_node] at h1 h2
          rw [dif_pos hint, dif_pos hint, dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)] at h1 h2
          rw [R.readPortOut_inr_eq _ _ _ (hshTree _)] at h1 h2
          dsimp only [readPortOut] at h1 h2
          have hbe : (⟨b.1, lt_of_lt_of_eq (by omega : b.1 < R.relWL_node v i s x + R.relWR_node v i s x)
              (htot.trans hwb.symm)⟩ : Fin (R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))) x)) = b :=
            Fin.ext rfl
          rw [hbe] at h1 h2
          exact h2.trans ((ih (2 * R.dRel v - (iL.1 + 1)) (by dsimp [iL]; omega) iL rfl s x _).trans h1.symm)
        · have hb_tot : b.1 < R.relWL_node v i s x + R.relWR_node v i s x :=
            lt_of_lt_of_eq b.2 (hwb.trans htot.symm)
          have hjb' : b.1 - R.relWL_node v i s x < R.relWR_node v i s x := by omega
          have h1 := hval.2 ⟨b.1 - R.relWL_node v i s x, hjb'⟩
          have h2 := hlift.2 ⟨b.1 - R.relWL_node v i s x, hjb'⟩
          dsimp only [relPortTo_node] at h1 h2
          rw [dif_pos hint, dif_pos hint, dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)] at h1 h2
          rw [R.readPortOut_inr_eq _ _ _ (hshTree _)] at h1 h2
          dsimp only [readPortOut] at h1 h2
          have hbe : (⟨R.relWL_node v i s x + (b.1 - R.relWL_node v i s x),
              lt_of_lt_of_eq (by omega : R.relWL_node v i s x + (b.1 - R.relWL_node v i s x) <
                R.relWL_node v i s x + R.relWR_node v i s x) (htot.trans hwb.symm)⟩ :
              Fin (R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))) x)) = b := Fin.ext (by dsimp only; omega)
          rw [hbe] at h1 h2
          exact h2.trans ((ih (2 * R.dRel v - (iR.1 + 1)) (by dsimp [iR]; omega) iR rfl s x _).trans h1.symm)
      · have hwL : R.relWL_node v i s x = R.nodeSliceW v i s x := by dsimp only [relWL_node]; rw [dif_neg hint]
        have hwb : R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))) x = R.nodeSliceW v i s x :=
          R.width_out_eEdge _ x
        have hjb : b.1 < R.relWL_node v i s x := lt_of_lt_of_eq b.2 (hwb.trans hwL.symm)
        have h1 := hval.1 ⟨b.1, hjb⟩
        have h2 := hlift.1 ⟨b.1, hjb⟩
        dsimp only [relPortTo_node] at h1 h2
        rw [dif_neg hint, dif_neg hint] at h1 h2
        have hgen : ∀ (rp : R.RP v) (hrv : (R.eRP v).symm ⟨i.1 + 1 - R.dRel v, by
            have hd := R.dRel_pos_of_tree i; have htsz := R.treeSz_eq_of_pos hd; have := i.2; omega⟩ = rp),
            R.readPortOut assign' (R.relPortTo_leaf v i s x hint rp hrv ⟨b.1, by omega⟩) =
              R.readPortOut assign' (R.relPortTo_leaf v i s x hint rp hrv
                ⟨R.relWL_node v i s x + R.relWR_node v i s x + b.1, by omega⟩) →
            R.readPortOut (R.liftAssign (R.extractAssign assign')) (R.relPortTo_leaf v i s x hint rp hrv ⟨b.1, by omega⟩) =
              R.readPortOut (R.liftAssign (R.extractAssign assign')) (R.relPortTo_leaf v i s x hint rp hrv
                ⟨R.relWL_node v i s x + R.relWR_node v i s x + b.1, by omega⟩) →
            R.liftAssign (R.extractAssign assign') (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))) x b =
              assign' (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))) x b := by
          rintro (⟨e, hnk, hs_e⟩ | ⟨e, hnk, hd_e⟩) hrv h1' h2'
          · dsimp only [relPortTo_leaf] at h1' h2'
            rw [dif_pos (by rw [← hwL]; exact hjb), dif_neg (by rw [hwL]; omega)] at h1' h2'
            dsimp only [readPortOut] at h1' h2'
            have hbe : (⟨b.1, lt_of_lt_of_eq hjb (hwL.trans hwb.symm)⟩ :
                Fin (R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))) x)) = b := Fin.ext rfl
            rw [hbe] at h1' h2'
            exact h2'.trans ((R.liftAssign_extractAssign_leaf assign' e hnk s (R.leafDelta e hnk x s) x _).trans h1'.symm)
          · dsimp only [relPortTo_leaf] at h1' h2'
            rw [dif_pos (by rw [← hwL]; exact hjb), dif_neg (by rw [hwL]; omega)] at h1' h2'
            dsimp only [readPortOut] at h1' h2'
            have hbe : (⟨b.1, lt_of_lt_of_eq hjb (hwL.trans hwb.symm)⟩ :
                Fin (R.width_out (R.eEdge (Sum.inr (Sum.inr ⟨v, i, s⟩))) x)) = b := Fin.ext rfl
            rw [hbe] at h1' h2'
            exact h2'.trans ((R.liftAssign_extractAssign_leaf assign' e hnk (R.leafDeltaInv e hnk x s) s _ _).trans h1'.symm)
        exact hgen _ rfl h1 h2
  funext e' x b
  have hgen : ∀ (eT : R.EdgeT) (heq : R.eEdge eT = e') (b' : Fin (R.width_out (R.eEdge eT) x)),
      R.liftAssign (R.extractAssign assign') (R.eEdge eT) x b' = assign' (R.eEdge eT) x b' := by
    intro eT _ b'
    rcases eT with ⟨e, hk⟩ | ⟨e, hnk, s₁, s₂⟩ | ⟨v, i, s⟩
    · rw [R.liftAssign_eEdge]; dsimp only [liftAssignT, extractAssign]; rw [dif_pos hk]
      exact congrArg _ (Fin.ext rfl)
    · exact R.liftAssign_extractAssign_leaf assign' e hnk s₁ s₂ x b'
    · exact htree v (2 * R.dRel v - (i.1 + 1)) i rfl s x b'
  have hcast : R.eEdge (R.eEdge.symm e') = e' := R.eEdge.apply_symm_apply e'
  have hres := hgen (R.eEdge.symm e') hcast (b.cast (by rw [hcast]))
  generalize R.eEdge (R.eEdge.symm e') = e'' at hcast hres
  subst hcast; exact hres

private lemma readPort_origPortEquiv_liftAssign (assign : R.AssignIn)
    (v : Fin R.H) (s : Fin (R.numSlots (R.origHost v))) (x : Fin R.μ → Bool) :
    (∀ (e : Fin R.E) (hs : R.src e = v) (b : Fin (R.width e x)),
      R.readPortOut (R.liftAssign assign) (R.origPortEquiv v s x (Sum.inl ⟨e, hs, b⟩)) =
        assign e x b) ∧
    (∀ (e : Fin R.E) (hd : R.dst e = v) (b : Fin (R.width e (xorVec x (R.shift e)))),
      R.readPortOut (R.liftAssign assign) (R.origPortEquiv v s x (Sum.inr ⟨e, hd, b⟩)) =
        assign e (xorVec x (R.shift e)) b) := by
  have hs0 : s = ⟨0, by rw [R.numSlots_orig v]; omega⟩ := by
    ext; have := s.2; have := R.numSlots_orig v; omega
  subst hs0
  have hcast_eq : ∀ {a c : ℕ} (h1 : a = c) (h2 : c = a) (y : Fin a), (y.cast h1).cast h2 = y :=
    fun _ _ _ => Fin.ext rfl
  constructor
  · intro e hs b
    change R.readPortOut (R.liftAssign assign) (R.origPortTo_slot v x (Sum.inl ⟨e, hs, b⟩)) = _
    dsimp only [origPortTo_slot]
    by_cases hk : R.isKeep e = true
    · rw [dif_pos hk]; dsimp only [readPortOut]; rw [R.liftAssign_eEdge]; rfl
    · rw [dif_neg hk]
      have hnk : R.isKeep e = false := Bool.eq_false_iff.mpr hk
      have hsh0 : ∀ (hpos : 0 < R.treeSz v) (s' : Fin R.S_split),
          xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨0, hpos⟩, s'⟩)))) = x :=
        fun _ _ => by rw [shift_out_eEdge]; exact xorVec_zero x
      rw [R.readPortOut_inr_eq _ _ _ (hsh0 _ _), R.liftAssign_eEdge]
      dsimp only [liftAssignT, treeBit, widthT, nodeSliceW]
      rw [sliceEquiv_symm_eq_of_val R.hS]
      swap; · rfl
      have hhd : 1 ≤ R.dRel v := Nat.pos_of_ne_zero (by intro h0; have := (R.eRP v (Sum.inl ⟨e, hnk, hs⟩)).2; omega)
      have hpos : 0 < R.treeSz v := by rw [R.treeSz_eq_of_pos hhd]; omega
      have hbw : R.width e x = R.leafW v x (R.eRP v (Sum.inl ⟨e, hnk, hs⟩)) := by
        dsimp only [leafW]; rw [(R.eRP v).symm_apply_apply]
      have hpb : dfsBitPos (R.dRel v) hhd (R.leafW v x) (0 + 1) (by omega) (by omega)
          (((dfsRootEquiv (R.dRel v) hhd (R.leafW v x)).symm
            ⟨R.eRP v (Sum.inl ⟨e, hnk, hs⟩), b.cast hbw⟩).cast (R.nodeSubW_root_eq v hpos x).symm) =
          ⟨R.eRP v (Sum.inl ⟨e, hnk, hs⟩), b.cast hbw⟩ :=
        (dfsRootEquiv (R.dRel v) hhd (R.leafW v x)).apply_symm_apply _
      refine (R.leafBit_congr assign v x hpb).trans ?_; dsimp only [leafBit]
      split
      · rename_i e' hnk' hs' hrv'
        have h1 := (R.eRP v).symm_apply_apply (Sum.inl ⟨e, hnk, hs⟩)
        rw [h1] at hrv'; injection hrv' with h2; cases h2
        rfl
      · rename_i _ _ _ hrv'
        have h1 := (R.eRP v).symm_apply_apply (Sum.inl ⟨e, hnk, hs⟩)
        rw [h1] at hrv'; cases hrv'
  · intro e hd' b
    change R.readPortOut (R.liftAssign assign) (R.origPortTo_slot v x (Sum.inr ⟨e, hd', b⟩)) = _
    dsimp only [origPortTo_slot]
    by_cases hk : R.isKeep e = true
    · rw [dif_pos hk]
      have hsh : xorVec x (R.shift_out (R.eEdge (Sum.inl ⟨e, hk⟩))) = xorVec x (R.shift e) := by
        rw [shift_out_eEdge]; rfl
      rw [R.readPortOut_inr_eq _ _ _ hsh, R.liftAssign_eEdge]; rfl
    · rw [dif_neg hk]
      have hnk : R.isKeep e = false := Bool.eq_false_iff.mpr hk
      have hsh0 : ∀ (hpos : 0 < R.treeSz v) (s' : Fin R.S_split),
          xorVec x (R.shift_out (R.eEdge (Sum.inr (Sum.inr ⟨v, ⟨0, hpos⟩, s'⟩)))) = x :=
        fun _ _ => by rw [shift_out_eEdge]; exact xorVec_zero x
      rw [R.readPortOut_inr_eq _ _ _ (hsh0 _ _), R.liftAssign_eEdge]
      dsimp only [liftAssignT, treeBit, widthT, nodeSliceW]
      rw [sliceEquiv_symm_eq_of_val R.hS]
      swap; · rfl
      have hhd : 1 ≤ R.dRel v := Nat.pos_of_ne_zero (by intro h0; have := (R.eRP v (Sum.inr ⟨e, hnk, hd'⟩)).2; omega)
      have hpos : 0 < R.treeSz v := by rw [R.treeSz_eq_of_pos hhd]; omega
      have hbw : R.width e (xorVec x (R.shift e)) = R.leafW v x (R.eRP v (Sum.inr ⟨e, hnk, hd'⟩)) := by
        dsimp only [leafW]; rw [(R.eRP v).symm_apply_apply]
      have hpb : dfsBitPos (R.dRel v) hhd (R.leafW v x) (0 + 1) (by omega) (by omega)
          (((dfsRootEquiv (R.dRel v) hhd (R.leafW v x)).symm
            ⟨R.eRP v (Sum.inr ⟨e, hnk, hd'⟩), b.cast hbw⟩).cast (R.nodeSubW_root_eq v hpos x).symm) =
          ⟨R.eRP v (Sum.inr ⟨e, hnk, hd'⟩), b.cast hbw⟩ :=
        (dfsRootEquiv (R.dRel v) hhd (R.leafW v x)).apply_symm_apply _
      refine (R.leafBit_congr assign v x hpb).trans ?_; dsimp only [leafBit]
      split
      · rename_i _ _ _ hrv'
        have h1 := (R.eRP v).symm_apply_apply (Sum.inr ⟨e, hnk, hd'⟩)
        rw [h1] at hrv'; cases hrv'
      · rename_i e' hnk' hd0 hrv'
        have h1 := (R.eRP v).symm_apply_apply (Sum.inr ⟨e, hnk, hd'⟩)
        rw [h1] at hrv'; injection hrv' with h2; cases h2
        rfl

private lemma host_prod_split {K : Type} [CommMonoid K]
    (f : ∀ h : Fin R.H_out, Fin (R.numSlots h) → K) :
    (∏ h : Fin R.H_out, ∏ s : Fin (R.numSlots h), f h s) =
      (∏ v : Fin R.H, f (R.origHost v) ⟨0, by rw [R.numSlots_orig v]; omega⟩) *
      (∏ v : Fin R.H, ∏ i : Fin (R.treeSz v), ∏ s : Fin R.S_split,
        f (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm)) := by
  rw [← Fintype.prod_equiv R.eHost (fun t => ∏ s : Fin (R.numSlots (R.eHost t)), f (R.eHost t) s)
    (fun h => ∏ s : Fin (R.numSlots h), f h s) (fun _ => rfl)]
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    change (∏ s : Fin (R.numSlots (R.origHost v)), f (R.origHost v) s) = _
    rw [Finset.prod_eq_single ⟨0, by rw [R.numSlots_orig v]; omega⟩]
    · intro s _ hs; exfalso; apply hs; ext; have := s.2; have := R.numSlots_orig v; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ => ?_
    change (∏ s : Fin (R.numSlots (R.relayHost v i)), f (R.relayHost v i) s) = _
    exact (Fintype.prod_equiv (finCongr (R.numSlots_relay v i).symm)
      (fun s : Fin R.S_split => f (R.relayHost v i) (s.cast (R.numSlots_relay v i).symm))
      (fun s => f (R.relayHost v i) s) (fun _ => rfl)).symm

private lemma eval_preserve (K : Type) [Field K]
    (extDeg : Fin R.H → (Fin R.μ → Bool) → ℕ)
    (table : ∀ (v : Fin R.H) (x : Fin R.μ → Bool),
      (Fin (extDeg v x) → Bool) →
      ((e : Fin R.E) → R.src e = v → Fin (R.width e x) → Bool) →
      ((e : Fin R.E) → R.dst e = v → Fin (R.width e (xorVec x (R.shift e))) → Bool) → K)
    (ext : ∀ v x, Fin (extDeg v x) → Bool) :
    (∑ assign : R.AssignIn,
      ∏ v : Fin R.H, ∏ x : Fin R.μ → Bool,
        table v x (ext v x)
          (fun e _ b => assign e x b)
          (fun e _ b => assign e (xorVec x (R.shift e)) b)) =
    ∑ assign' : R.AssignOut,
      ∏ h : Fin R.H_out, ∏ s : Fin (R.numSlots h), ∏ x : Fin R.μ → Bool,
        if hh : h ∈ Set.range R.origHost then
          let v := Classical.choose hh
          have hv : R.origHost v = h := Classical.choose_spec hh
          let sv : Fin (R.numSlots (R.origHost v)) := s.cast (congrArg R.numSlots hv.symm)
          let readPort := fun p => R.readPortOut assign' (R.origPortEquiv v sv x p)
          table v x (ext v x)
            (fun e he b => readPort (Sum.inl ⟨e, he, b⟩))
            (fun e he b => readPort (Sum.inr ⟨e, he, b⟩))
        else
          relaySplitTab K 0 (R.relWL h hh s x) (R.relWR h hh s x)
            (fun q => R.readPortOut assign' (R.relPortEquiv h hh s x q)) := by
  let termOut (assign' : R.AssignOut) : K :=
    ∏ h : Fin R.H_out, ∏ s : Fin (R.numSlots h), ∏ x : Fin R.μ → Bool,
      if hh : h ∈ Set.range R.origHost then
        let v := Classical.choose hh
        have hv : R.origHost v = h := Classical.choose_spec hh
        let sv : Fin (R.numSlots (R.origHost v)) := s.cast (congrArg R.numSlots hv.symm)
        let readPort := fun p => R.readPortOut assign' (R.origPortEquiv v sv x p)
        table v x (ext v x)
          (fun e he b => readPort (Sum.inl ⟨e, he, b⟩))
          (fun e he b => readPort (Sum.inr ⟨e, he, b⟩))
      else
        relaySplitTab K 0 (R.relWL h hh s x) (R.relWR h hh s x)
          (fun q => R.readPortOut assign' (R.relPortEquiv h hh s x q))
  change _ = ∑ assign' : R.AssignOut, termOut assign'
  have hsplit : ∀ assign' : R.AssignOut,
      termOut assign' =
        (∏ v : Fin R.H, ∏ x : Fin R.μ → Bool,
          let s0 : Fin (R.numSlots (R.origHost v)) := ⟨0, by rw [R.numSlots_orig v]; omega⟩
          let readPort := fun p => R.readPortOut assign' (R.origPortEquiv v s0 x p)
          table v x (ext v x)
            (fun e he b => readPort (Sum.inl ⟨e, he, b⟩))
            (fun e he b => readPort (Sum.inr ⟨e, he, b⟩))) *
        (∏ v : Fin R.H, ∏ i : Fin (R.treeSz v), ∏ s : Fin R.S_split, ∏ x : Fin R.μ → Bool,
          if R.ValidRelayNode assign' v i s x then (1 : K) else 0) := by
    intro assign'
    dsimp only [termOut]
    rw [R.host_prod_split]
    congr 1
    · refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun x _ => ?_
      have hm : R.origHost v ∈ Set.range R.origHost := ⟨v, rfl⟩
      rw [dif_pos hm]
      have hch : Classical.choose hm = v := R.origHost.injective (Classical.choose_spec hm)
      generalize_proofs hv
      generalize Classical.choose hm = v' at hch hv ⊢
      subst hch; rfl
    · refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ =>
        Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun x _ => ?_
      have hnot : R.relayHost v i ∉ Set.range R.origHost := by
        rintro ⟨u, hu⟩; rw [origHost_apply] at hu; have := R.eHost.injective hu; cases this
      rw [dif_neg hnot]
      exact R.relaySplitTab_eq_one_iff K assign' v i s x hnot
  have hzero : ∀ assign' : R.AssignOut,
      ¬ (∀ v i s x, R.ValidRelayNode assign' v i s x) → termOut assign' = 0 := by
    intro assign' hnv
    rw [hsplit assign']
    push Not at hnv
    rcases hnv with ⟨v, i, s, x, hbad⟩
    have hprod0 : (∏ v : Fin R.H, ∏ i : Fin (R.treeSz v), ∏ s : Fin R.S_split, ∏ x : Fin R.μ → Bool,
        if R.ValidRelayNode assign' v i s x then (1 : K) else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [if_neg hbad]
    rw [hprod0, mul_zero]
  have hlift_term : ∀ assign : R.AssignIn,
      termOut (R.liftAssign assign) =
        ∏ v : Fin R.H, ∏ x : Fin R.μ → Bool,
          table v x (ext v x)
            (fun e _ b => assign e x b)
            (fun e _ b => assign e (xorVec x (R.shift e)) b) := by
    intro assign
    rw [hsplit]
    have hprod1 : (∏ v : Fin R.H, ∏ i : Fin (R.treeSz v), ∏ s : Fin R.S_split, ∏ x : Fin R.μ → Bool,
        if R.ValidRelayNode (R.liftAssign assign) v i s x then (1 : K) else 0) = 1 :=
      Finset.prod_eq_one fun v _ => Finset.prod_eq_one fun i _ =>
        Finset.prod_eq_one fun s _ => Finset.prod_eq_one fun x _ =>
          if_pos (R.valid_liftAssign assign v i s x)
    rw [hprod1, mul_one]
    refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun x _ => ?_
    have hr := R.readPort_origPortEquiv_liftAssign assign v ⟨0, by rw [R.numSlots_orig v]; omega⟩ x
    dsimp only
    congr 1
    · funext e he b; exact hr.1 e he b
    · funext e he b; exact hr.2 e he b
  symm
  rw [← Finset.sum_subset (Finset.filter_subset (fun a => ∀ v i s x, R.ValidRelayNode a v i s x) Finset.univ)]
  · rw [Finset.sum_subtype (Finset.univ.filter fun a => ∀ v i s x, R.ValidRelayNode a v i s x)
      (p := fun a => ∀ v i s x, R.ValidRelayNode a v i s x) (fun _ => by simp) termOut]
    let eValid : R.AssignIn ≃ { a : R.AssignOut // ∀ v i s x, R.ValidRelayNode a v i s x } :=
      { toFun := fun a => ⟨R.liftAssign a, R.valid_liftAssign a⟩
        invFun := fun a => R.extractAssign a.1
        left_inv := R.extractAssign_liftAssign
        right_inv := fun ⟨a, ha⟩ => Subtype.ext (R.liftAssign_extractAssign_of_valid a ha) }
    rw [← Fintype.sum_equiv eValid (fun a => termOut (R.liftAssign a)) (fun a => termOut a.1) (fun _ => rfl)]
    exact Finset.sum_congr rfl fun a _ => hlift_term a
  · intro a _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact hzero a hnot

private lemma explicit_relay_masked_R (K : Type) [Field K] (R : MaskedRelayData) :
    let relWidth (v : Fin R.H) (x : Fin R.μ → Bool) : ℕ :=
      (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false ∧ R.src e = v), R.width e x) +
      (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false ∧ R.dst e = v),
        R.width e (xorVec x (R.shift e)))
    let keepWidth (v : Fin R.H) (x : Fin R.μ → Bool) : ℕ :=
      (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.src e = v), R.width e x) +
      (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.dst e = v),
        R.width e (xorVec x (R.shift e)))
    let L_t : ℕ := 1 + Nat.clog 2 R.D_rel
    ∃ (H_out : ℕ) (adj : Fin H_out → Fin H_out → Bool)
      (origHost : Fin R.H ↪ Fin H_out)
      (relayRoot : Fin H_out → Fin R.H)
      (numSlots : Fin H_out → ℕ)
      (E_out : ℕ)
      (src_out dst_out : Fin E_out → Σ h : Fin H_out, Fin (numSlots h))
      (shift_out : Fin E_out → (Fin R.μ → Bool))
      (width_out : Fin E_out → (Fin R.μ → Bool) → ℕ),
      let deg_out (h : Fin H_out) (s : Fin (numSlots h)) (x : Fin R.μ → Bool) : ℕ :=
        (∑ e' ∈ Finset.univ.filter (fun e' => src_out e' = ⟨h, s⟩), width_out e' x) +
        (∑ e' ∈ Finset.univ.filter (fun e' => dst_out e' = ⟨h, s⟩),
          width_out e' (xorVec x (shift_out e')))
      H_out ≤ R.H * (1 + 2 * R.D_rel) ∧
      (∀ h₁ h₂, adj h₁ h₂ = adj h₂ h₁) ∧
      (∀ h₁, adj h₁ h₁ = false) ∧
      (∀ h₁, (Finset.univ.filter fun h₂ => adj h₁ h₂ = true).card ≤ 4) ∧
      (∀ h₁, ((Finset.univ.filter fun e' : Fin E_out =>
        (src_out e').1 = h₁ ∨ (dst_out e').1 = h₁).image
          (fun e' => (if (src_out e').1 = h₁ then (dst_out e').1 else (src_out e').1,
            shift_out e'))).card ≤ 4) ∧
      (∀ v, relayRoot (origHost v) = v) ∧
      (∀ v, numSlots (origHost v) = 1) ∧
      (∀ h, h ∉ Set.range origHost → numSlots h = R.S_split) ∧
      (∀ h, 1 ≤ numSlots h) ∧
      (∀ e', (src_out e').1 ≠ (dst_out e').1 ∧ adj (src_out e').1 (dst_out e').1 = true) ∧
      (∀ v s x, deg_out (origHost v) s x = keepWidth v x + relWidth v x) ∧
      (∀ h x, (∑ s : Fin (numSlots h), deg_out h s x) ≤
        if h ∈ Set.range origHost then keepWidth (relayRoot h) x + relWidth (relayRoot h) x
        else 2 * relWidth (relayRoot h) x) ∧
      (∀ u_min : ℕ, (∀ e x, R.width e x = 0 ∨ u_min ≤ R.width e x) →
        ∀ h s x, h ∉ Set.range origHost →
          deg_out h s x = 0 ∨ 2 * (u_min / R.S_split) ≤ deg_out h s x) ∧
      (∀ (extDeg : Fin R.H → (Fin R.μ → Bool) → ℕ),
        let fullDeg (h : Fin H_out) (s : Fin (numSlots h)) (x : Fin R.μ → Bool) : ℕ :=
          (if hh : h ∈ Set.range origHost then extDeg (Classical.choose hh) x else 0) +
          deg_out h s x
        (∑ h : Fin H_out, ∑ s : Fin (numSlots h), ∑ x : Fin R.μ → Bool, fullDeg h s x) ≤
          (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, extDeg v x) +
          2 * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true),
            ∑ x : Fin R.μ → Bool, R.width e x) +
          (4 * L_t + 2) * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false),
            ∑ x : Fin R.μ → Bool, R.width e x) ∧
        (∑ h : Fin H_out, ∑ s : Fin (numSlots h), ∑ x : Fin R.μ → Bool, (fullDeg h s x) ^ 2) ≤
          (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool,
            (extDeg v x + keepWidth v x + relWidth v x) ^ 2) +
          (4 * L_t * (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, (relWidth v x) ^ 2)) / R.S_split +
          16 * L_t * (∑ v : Fin R.H, ∑ x : Fin R.μ → Bool, relWidth v x) +
          8 * R.S_split * H_out * 2 ^ R.μ) ∧
      ∃ (relWL relWR : ∀ (h : Fin H_out), h ∉ Set.range origHost →
          Fin (numSlots h) → (Fin R.μ → Bool) → ℕ)
        (relPortEquiv : ∀ (h : Fin H_out) (hh : h ∉ Set.range origHost)
          (s : Fin (numSlots h)) (x : Fin R.μ → Bool),
          Fin (2 * (relWL h hh s x + relWR h hh s x)) ≃
            (Σ' (e' : Fin E_out) (_ : src_out e' = ⟨h, s⟩), Fin (width_out e' x)) ⊕
            (Σ' (e' : Fin E_out) (_ : dst_out e' = ⟨h, s⟩),
              Fin (width_out e' (xorVec x (shift_out e')))))
        (origPortEquiv : ∀ (v : Fin R.H) (s : Fin (numSlots (origHost v))) (x : Fin R.μ → Bool),
          ((Σ' (e : Fin R.E) (_ : R.src e = v), Fin (R.width e x)) ⊕
           (Σ' (e : Fin R.E) (_ : R.dst e = v), Fin (R.width e (xorVec x (R.shift e))))) ≃
          ((Σ' (e' : Fin E_out) (_ : src_out e' = ⟨origHost v, s⟩), Fin (width_out e' x)) ⊕
           (Σ' (e' : Fin E_out) (_ : dst_out e' = ⟨origHost v, s⟩),
             Fin (width_out e' (xorVec x (shift_out e')))))),
        (∀ h hh s x, deg_out h s x = 2 * (relWL h hh s x + relWR h hh s x)) ∧
        ∀ (extDeg : Fin R.H → (Fin R.μ → Bool) → ℕ)
          (table : ∀ (v : Fin R.H) (x : Fin R.μ → Bool),
            (Fin (extDeg v x) → Bool) →
            ((e : Fin R.E) → R.src e = v → Fin (R.width e x) → Bool) →
            ((e : Fin R.E) → R.dst e = v → Fin (R.width e (xorVec x (R.shift e))) → Bool) → K)
          (ext : ∀ v x, Fin (extDeg v x) → Bool),
          (∑ assign : (e : Fin R.E) → (x : Fin R.μ → Bool) → Fin (R.width e x) → Bool,
            ∏ v : Fin R.H, ∏ x : Fin R.μ → Bool,
              table v x (ext v x)
                (fun e _ b => assign e x b)
                (fun e _ b => assign e (xorVec x (R.shift e)) b)) =
          ∑ assign' : (e' : Fin E_out) → (x : Fin R.μ → Bool) → Fin (width_out e' x) → Bool,
            ∏ h : Fin H_out, ∏ s : Fin (numSlots h), ∏ x : Fin R.μ → Bool,
              if hh : h ∈ Set.range origHost then
                let v := Classical.choose hh
                have hv : origHost v = h := Classical.choose_spec hh
                let sv : Fin (numSlots (origHost v)) := s.cast (congrArg numSlots hv.symm)
                let readPort := fun p =>
                  (match origPortEquiv v sv x p with
                  | Sum.inl ⟨e', _, b⟩ => assign' e' x b
                  | Sum.inr ⟨e', _, b⟩ => assign' e' (xorVec x (shift_out e')) b)
                table v x (ext v x)
                  (fun e he b => readPort (Sum.inl ⟨e, he, b⟩))
                  (fun e he b => readPort (Sum.inr ⟨e, he, b⟩))
              else
                relaySplitTab K 0 (relWL h hh s x) (relWR h hh s x) (fun q =>
                  match relPortEquiv h hh s x q with
                  | Sum.inl ⟨e', _, b⟩ => assign' e' x b
                  | Sum.inr ⟨e', _, b⟩ => assign' e' (xorVec x (shift_out e')) b) := by
  have hp := R.host_props
  refine ⟨R.H_out, R.adj, R.origHost, R.relayRoot, R.numSlots, R.E_out,
    R.src_out, R.dst_out, R.shift_out, R.width_out,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, R.incPairs_card_le_four,
    hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2,
    R.edge_adj, R.deg_out_orig, R.host_sum_bound, R.min_width_bound,
    fun extDeg => ⟨R.deg_sum_le extDeg, R.deg_sq_sum_le extDeg⟩,
    R.relWL, R.relWR, R.relPortEquiv, R.origPortEquiv,
    R.deg_out_eq_two_mul_relWL_add_relWR, ?_⟩
  intro extDeg table ext
  refine (R.eval_preserve K extDeg table ext).trans ?_
  refine Finset.sum_congr rfl fun assign' _ => Finset.prod_congr rfl fun h _ =>
    Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun x _ => ?_
  split_ifs with hh
  · dsimp only
    congr 1
    · funext e he b; cases R.origPortEquiv _ _ _ _ <;> rfl
    · funext e he b; cases R.origPortEquiv _ _ _ _ <;> rfl
  · congr 1; funext q; cases R.relPortEquiv _ _ _ _ _ <;> rfl

end MaskedRelayData

end SimpleOmega94.CompressionMaskedRelay

open SimpleOmega94

theorem solution :
    let xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let perm3 : Fin 6 → Equiv.Perm (Fin 3) :=
      ![Equiv.refl (Fin 3),
        Equiv.swap (1 : Fin 3) 2,
        Equiv.swap (0 : Fin 3) 1,
        (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2),
        (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2),
        Equiv.swap (0 : Fin 3) 2]
    let relaySplitTab (K : Type) [Field K] (ord : Fin 6) (wL wR : ℕ) :
        (Fin (2 * (wL + wR)) → Bool) → K := fun y =>
      let bW : Fin 3 → ℕ := ![wL + wR, wL, wR]
      let off (k : Fin 3) : ℕ :=
        ∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 ord k').1 < (perm3 ord k).1), bW k'
      if (∀ j : Fin wL,
            ∃ (h0 : off 0 + j.1 < 2 * (wL + wR)) (h1 : off 1 + j.1 < 2 * (wL + wR)),
              y ⟨off 0 + j.1, h0⟩ = y ⟨off 1 + j.1, h1⟩) ∧
         (∀ j : Fin wR,
            ∃ (h0 : off 0 + wL + j.1 < 2 * (wL + wR)) (h2 : off 2 + j.1 < 2 * (wL + wR)),
              y ⟨off 0 + wL + j.1, h0⟩ = y ⟨off 2 + j.1, h2⟩)
      then 1 else 0
    ∀ (K : Type) [Field K] (H E μ D_rel S_split : ℕ),
      1 ≤ D_rel → 1 ≤ S_split →
      ∀ (src dst : Fin E → Fin H)
        (shift : Fin E → (Fin μ → Bool))
        (width : Fin E → (Fin μ → Bool) → ℕ)
        (isKeep : Fin E → Bool)
        (_hNoLoop : ∀ e, src e ≠ dst e)
        (_hKeepDeg : ∀ v : Fin H,
          (Finset.univ.filter fun e => isKeep e = true ∧ src e = v).card +
          (Finset.univ.filter fun e => isKeep e = true ∧ dst e = v).card ≤ 3)
        (_hRelDeg : ∀ v : Fin H,
          (Finset.univ.filter fun e => isKeep e = false ∧ src e = v).card +
          (Finset.univ.filter fun e => isKeep e = false ∧ dst e = v).card ≤ D_rel),
        let relWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false ∧ src e = v), width e x) +
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false ∧ dst e = v),
            width e (xorVec x (shift e)))
        let keepWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true ∧ src e = v), width e x) +
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true ∧ dst e = v),
            width e (xorVec x (shift e)))
        let L_t : ℕ := 1 + Nat.clog 2 D_rel
        ∃ (H_out : ℕ) (adj : Fin H_out → Fin H_out → Bool)
          (origHost : Fin H ↪ Fin H_out)
          (relayRoot : Fin H_out → Fin H)
          (numSlots : Fin H_out → ℕ)
          (E_out : ℕ)
          (src_out dst_out : Fin E_out → Σ h : Fin H_out, Fin (numSlots h))
          (shift_out : Fin E_out → (Fin μ → Bool))
          (width_out : Fin E_out → (Fin μ → Bool) → ℕ),
          let deg_out (h : Fin H_out) (s : Fin (numSlots h)) (x : Fin μ → Bool) : ℕ :=
            (∑ e' ∈ Finset.univ.filter (fun e' => src_out e' = ⟨h, s⟩), width_out e' x) +
            (∑ e' ∈ Finset.univ.filter (fun e' => dst_out e' = ⟨h, s⟩),
              width_out e' (xorVec x (shift_out e')))
          H_out ≤ H * (1 + 2 * D_rel) ∧
          (∀ h₁ h₂, adj h₁ h₂ = adj h₂ h₁) ∧
          (∀ h₁, adj h₁ h₁ = false) ∧
          (∀ h₁, (Finset.univ.filter fun h₂ => adj h₁ h₂ = true).card ≤ 4) ∧
          (∀ h₁, ((Finset.univ.filter fun e' : Fin E_out =>
            (src_out e').1 = h₁ ∨ (dst_out e').1 = h₁).image
              (fun e' => (if (src_out e').1 = h₁ then (dst_out e').1 else (src_out e').1,
                shift_out e'))).card ≤ 4) ∧
          (∀ v, relayRoot (origHost v) = v) ∧
          (∀ v, numSlots (origHost v) = 1) ∧
          (∀ h, h ∉ Set.range origHost → numSlots h = S_split) ∧
          (∀ h, 1 ≤ numSlots h) ∧
          (∀ e', (src_out e').1 ≠ (dst_out e').1 ∧ adj (src_out e').1 (dst_out e').1 = true) ∧
          -- Exact degree at original vertices, host-cell sums, and minimum nonzero relay width
          (∀ v s x, deg_out (origHost v) s x = keepWidth v x + relWidth v x) ∧
          (∀ h x, (∑ s : Fin (numSlots h), deg_out h s x) ≤
            if h ∈ Set.range origHost then keepWidth (relayRoot h) x + relWidth (relayRoot h) x
            else 2 * relWidth (relayRoot h) x) ∧
          (∀ u_min : ℕ, (∀ e x, width e x = 0 ∨ u_min ≤ width e x) →
            ∀ h s x, h ∉ Set.range origHost →
              deg_out h s x = 0 ∨ 2 * (u_min / S_split) ≤ deg_out h s x) ∧
          -- Total degree and squared-degree bounds across all `2^μ` blocks
          (∀ (extDeg : Fin H → (Fin μ → Bool) → ℕ),
            let fullDeg (h : Fin H_out) (s : Fin (numSlots h)) (x : Fin μ → Bool) : ℕ :=
              (if hh : h ∈ Set.range origHost then extDeg (Classical.choose hh) x else 0) +
              deg_out h s x
            (∑ h : Fin H_out, ∑ s : Fin (numSlots h), ∑ x : Fin μ → Bool, fullDeg h s x) ≤
              (∑ v : Fin H, ∑ x : Fin μ → Bool, extDeg v x) +
              2 * (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true),
                ∑ x : Fin μ → Bool, width e x) +
              (4 * L_t + 2) * (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false),
                ∑ x : Fin μ → Bool, width e x) ∧
            (∑ h : Fin H_out, ∑ s : Fin (numSlots h), ∑ x : Fin μ → Bool, (fullDeg h s x) ^ 2) ≤
              (∑ v : Fin H, ∑ x : Fin μ → Bool,
                (extDeg v x + keepWidth v x + relWidth v x) ^ 2) +
              (4 * L_t * (∑ v : Fin H, ∑ x : Fin μ → Bool, (relWidth v x) ^ 2)) / S_split +
              16 * L_t * (∑ v : Fin H, ∑ x : Fin μ → Bool, relWidth v x) +
              8 * S_split * H_out * 2 ^ μ) ∧
          -- Explicit `relaySplitTab` on every relay vertex and exact evaluation preservation
          ∃ (relWL relWR : ∀ (h : Fin H_out), h ∉ Set.range origHost →
              Fin (numSlots h) → (Fin μ → Bool) → ℕ)
            (relPortEquiv : ∀ (h : Fin H_out) (hh : h ∉ Set.range origHost)
              (s : Fin (numSlots h)) (x : Fin μ → Bool),
              Fin (2 * (relWL h hh s x + relWR h hh s x)) ≃
                (Σ' (e' : Fin E_out) (_ : src_out e' = ⟨h, s⟩), Fin (width_out e' x)) ⊕
                (Σ' (e' : Fin E_out) (_ : dst_out e' = ⟨h, s⟩),
                  Fin (width_out e' (xorVec x (shift_out e')))))
            (origPortEquiv : ∀ (v : Fin H) (s : Fin (numSlots (origHost v))) (x : Fin μ → Bool),
              ((Σ' (e : Fin E) (_ : src e = v), Fin (width e x)) ⊕
               (Σ' (e : Fin E) (_ : dst e = v), Fin (width e (xorVec x (shift e))))) ≃
              ((Σ' (e' : Fin E_out) (_ : src_out e' = ⟨origHost v, s⟩), Fin (width_out e' x)) ⊕
               (Σ' (e' : Fin E_out) (_ : dst_out e' = ⟨origHost v, s⟩),
                 Fin (width_out e' (xorVec x (shift_out e')))))),
            (∀ h hh s x, deg_out h s x = 2 * (relWL h hh s x + relWR h hh s x)) ∧
            ∀ (extDeg : Fin H → (Fin μ → Bool) → ℕ)
              (table : ∀ (v : Fin H) (x : Fin μ → Bool),
                (Fin (extDeg v x) → Bool) →
                ((e : Fin E) → src e = v → Fin (width e x) → Bool) →
                ((e : Fin E) → dst e = v → Fin (width e (xorVec x (shift e))) → Bool) → K)
              (ext : ∀ v x, Fin (extDeg v x) → Bool),
              (∑ assign : (e : Fin E) → (x : Fin μ → Bool) → Fin (width e x) → Bool,
                ∏ v : Fin H, ∏ x : Fin μ → Bool,
                  table v x (ext v x)
                    (fun e _ b => assign e x b)
                    (fun e _ b => assign e (xorVec x (shift e)) b)) =
              ∑ assign' : (e' : Fin E_out) → (x : Fin μ → Bool) → Fin (width_out e' x) → Bool,
                ∏ h : Fin H_out, ∏ s : Fin (numSlots h), ∏ x : Fin μ → Bool,
                  if hh : h ∈ Set.range origHost then
                    let v := Classical.choose hh
                    have hv : origHost v = h := Classical.choose_spec hh
                    let sv : Fin (numSlots (origHost v)) := s.cast (congrArg numSlots hv.symm)
                    let readPort := fun p =>
                      (match origPortEquiv v sv x p with
                      | Sum.inl ⟨e', _, b⟩ => assign' e' x b
                      | Sum.inr ⟨e', _, b⟩ => assign' e' (xorVec x (shift_out e')) b)
                    table v x (ext v x)
                      (fun e he b => readPort (Sum.inl ⟨e, he, b⟩))
                      (fun e he b => readPort (Sum.inr ⟨e, he, b⟩))
                  else
                    relaySplitTab K 0 (relWL h hh s x) (relWR h hh s x) (fun q =>
                      match relPortEquiv h hh s x q with
                      | Sum.inl ⟨e', _, b⟩ => assign' e' x b
                      | Sum.inr ⟨e', _, b⟩ => assign' e' (xorVec x (shift_out e')) b) := by
  intro xorVec perm3 relaySplitTab K _ H E μ D_rel S_split hD hS src dst shift width isKeep hNoLoop hKeepDeg hRelDeg
  rcases SimpleOmega94.CompressionMaskedRelay.MaskedRelayData.explicit_relay_masked_R K
      ⟨H, E, μ, D_rel, S_split, hD, hS, src, dst, shift, width, isKeep, hNoLoop, hKeepDeg, hRelDeg⟩ with
    ⟨H_out, adj, origHost, relayRoot, numSlots, E_out, src_out, dst_out, shift_out, width_out,
     h1, h2, h3, h4, h4b, h5, h6, h7, h8, h9, h10, h11, h12, h13,
     relWL, relWR, relPortEquiv, origPortEquiv, h14, h15⟩
  refine ⟨H_out, adj, origHost, relayRoot, numSlots, E_out, src_out, dst_out, shift_out, width_out,
    h1, h2, h3, h4, h4b, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    relWL, relWR, relPortEquiv, origPortEquiv, h14, ?_⟩
  intro extDeg table ext
  refine (h15 extDeg table ext).trans ?_
  refine Finset.sum_congr rfl fun assign' _ => Finset.prod_congr rfl fun h _ =>
    Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun x _ => ?_
  have hrt : ∀ wL wR f,
      SimpleOmega94.CompressionMaskedRelay.relaySplitTab K 0 wL wR f =
        relaySplitTab K 0 wL wR f := fun _ _ _ => rfl
  by_cases hh : h ∈ Set.range origHost
  · rw [dif_pos hh, dif_pos hh]; dsimp only
    congr 1
    · funext e he b
      split <;> rename_i e₁ _ b₁ h1 <;> (split <;> rename_i e₂ _ b₂ h2 <;> (cases h1.symm.trans h2 <;> rfl))
    · funext e he b
      split <;> rename_i e₁ _ b₁ h1 <;> (split <;> rename_i e₂ _ b₂ h2 <;> (cases h1.symm.trans h2 <;> rfl))
  · rw [dif_neg hh, dif_neg hh, hrt]
    generalize relaySplitTab K 0 (relWL h hh s x) (relWR h hh s x) = F
    congr 1; funext q
    split <;> rename_i e₁ _ b₁ h1 <;> (split <;> rename_i e₂ _ b₂ h2 <;> (cases h1.symm.trans h2 <;> rfl))
