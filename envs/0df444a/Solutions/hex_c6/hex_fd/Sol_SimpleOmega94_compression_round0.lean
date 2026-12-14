-- Prove2me | solution 1 for SimpleOmega94.compression_round0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T18:19:39.532979+00:00
-- url     : https://prove2.me/submissions/604d8655-9dd8-40c5-a4e0-037ed0c6f537

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.CompressionRound0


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
      if (∀ j : Fin wL, y ⟨j.1, by omega⟩ = y ⟨wL + wR + j.1, by omega⟩) ∧
         (∀ j : Fin wR, y ⟨wL + j.1, by omega⟩ = y ⟨wL + wR + wL + j.1, by omega⟩)
      then 1 else 0 := by
  have hoff0 : (∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 0).1),
      (![wL + wR, wL, wR] : Fin 3 → ℕ) k') = 0 := by
    have hset : Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 0).1) = ∅ := by
      ext k'; fin_cases k' <;> simp [perm3]
    rw [hset, Finset.sum_empty]
  have hoff1 : (∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 1).1),
      (![wL + wR, wL, wR] : Fin 3 → ℕ) k') = wL + wR := by
    have hset : Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 1).1) = {0} := by
      ext k'; fin_cases k' <;> simp [perm3]
    rw [hset, Finset.sum_singleton]; rfl
  have hoff2 : (∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 2).1),
      (![wL + wR, wL, wR] : Fin 3 → ℕ) k') = wL + wR + wL := by
    have hset : Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 2).1) = {0, 1} := by
      ext k'; fin_cases k' <;> simp [perm3]
    rw [hset, Finset.sum_pair (by decide)]; rfl
  dsimp only [relaySplitTab]
  congr 1; apply propext; constructor
  · rintro ⟨hL, hR⟩; constructor
    · intro j; rcases hL j with ⟨h0, h1, heq⟩
      have he0 : (⟨_, h0⟩ : Fin (2 * (wL + wR))) = ⟨j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff0]; omega)
      have he1 : (⟨_, h1⟩ : Fin (2 * (wL + wR))) = ⟨wL + wR + j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff1])
      rw [← he0, ← he1]; exact heq
    · intro j; rcases hR j with ⟨h0, h2, heq⟩
      have he0 : (⟨_, h0⟩ : Fin (2 * (wL + wR))) = ⟨wL + j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff0]; omega)
      have he2 : (⟨_, h2⟩ : Fin (2 * (wL + wR))) = ⟨wL + wR + wL + j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff2])
      rw [← he0, ← he2]; exact heq
  · rintro ⟨hL, hR⟩; constructor
    · intro j; refine ⟨by rw [hoff0]; omega, by rw [hoff1]; omega, ?_⟩
      have he0 : (⟨(∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 0).1),
          (![wL + wR, wL, wR] : Fin 3 → ℕ) k') + j.1, by rw [hoff0]; omega⟩ : Fin (2 * (wL + wR))) =
          ⟨j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff0]; omega)
      have he1 : (⟨(∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 1).1),
          (![wL + wR, wL, wR] : Fin 3 → ℕ) k') + j.1, by rw [hoff1]; omega⟩ : Fin (2 * (wL + wR))) =
          ⟨wL + wR + j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff1])
      rw [he0, he1]; exact hL j
    · intro j; refine ⟨by rw [hoff0]; omega, by rw [hoff2]; omega, ?_⟩
      have he0 : (⟨(∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 0).1),
          (![wL + wR, wL, wR] : Fin 3 → ℕ) k') + wL + j.1, by rw [hoff0]; omega⟩ : Fin (2 * (wL + wR))) =
          ⟨wL + j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff0]; omega)
      have he2 : (⟨(∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 2).1),
          (![wL + wR, wL, wR] : Fin 3 → ℕ) k') + j.1, by rw [hoff2]; omega⟩ : Fin (2 * (wL + wR))) =
          ⟨wL + wR + wL + j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff2])
      rw [he0, he2]; exact hR j


/-! ## Section 1: Round-0 Balanced Binary Relay Tree and Dyadic Interval Stacking -/

private inductive MidNode : ℕ → Type
  | leaf (d : ℕ) (hd : d ≤ 1) : MidNode d
  | root (d : ℕ) (hd : 2 ≤ d) : MidNode d
  | left {d : ℕ} (hd : 2 ≤ d) : MidNode (d / 2) → MidNode d
  | right {d : ℕ} (hd : 2 ≤ d) : MidNode (d - d / 2) → MidNode d
  deriving DecidableEq

private def MidNode.w : {d : ℕ} → MidNode d → ℕ
  | _, MidNode.leaf d _ => d
  | _, MidNode.root d _ => d
  | _, MidNode.left _ l => l.w
  | _, MidNode.right _ r => r.w

private def MidNode.wL : {d : ℕ} → MidNode d → ℕ
  | _, MidNode.leaf d _ => d
  | _, MidNode.root d _ => d / 2
  | _, MidNode.left _ l => l.wL
  | _, MidNode.right _ r => r.wL

private def MidNode.wR : {d : ℕ} → MidNode d → ℕ
  | _, MidNode.leaf _ _ => 0
  | _, MidNode.root d _ => d - d / 2
  | _, MidNode.left _ l => l.wR
  | _, MidNode.right _ r => r.wR

private lemma MidNode.wL_add_wR {d : ℕ} (n : MidNode d) : n.wL + n.wR = n.w := by
  induction n with
  | leaf d _ => simp [wL, wR, w]
  | root d hd => dsimp only [wL, wR, w]; omega
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih

private lemma MidNode.w_bounds {d : ℕ} (hd : 1 ≤ d) (n : MidNode d) : 1 ≤ n.w ∧ n.w ≤ d := by
  induction n with
  | leaf d _ => exact ⟨hd, le_rfl⟩
  | root d _ => exact ⟨hd, le_rfl⟩
  | left h2 l ih =>
    have := ih (by omega)
    dsimp only [w]; omega
  | right h2 r ih =>
    have := ih (by omega)
    dsimp only [w]; omega

private def MidNode.rootOf (d : ℕ) : MidNode d :=
  if hd : d ≤ 1 then MidNode.leaf d hd else MidNode.root d (by omega)

private lemma MidNode.rootOf_w (d : ℕ) : (MidNode.rootOf d).w = d := by
  dsimp only [rootOf]; split_ifs <;> rfl

private def MidNode.all (d : ℕ) : List (MidNode d) :=
  if hd : d ≤ 1 then [MidNode.leaf d hd]
  else MidNode.root d (by omega) ::
    ((MidNode.all (d / 2)).map (MidNode.left (by omega)) ++
     (MidNode.all (d - d / 2)).map (MidNode.right (by omega)))
termination_by d
decreasing_by all_goals omega

private lemma MidNode.mem_all {d : ℕ} (n : MidNode d) : n ∈ MidNode.all d := by
  induction n with
  | leaf d hd => unfold MidNode.all; rw [dif_pos hd]; exact List.mem_singleton_self _
  | root d hd => unfold MidNode.all; rw [dif_neg (by omega)]; exact List.mem_cons_self
  | left hd l ih =>
    unfold MidNode.all; rw [dif_neg (by omega)]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem ih))
  | right hd r ih =>
    unfold MidNode.all; rw [dif_neg (by omega)]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem ih))

private lemma MidNode.nodup_all (d : ℕ) : (MidNode.all d).Nodup := by
  unfold MidNode.all
  split_ifs with hd
  · exact List.nodup_singleton _
  · have ihL := MidNode.nodup_all (d / 2)
    have ihR := MidNode.nodup_all (d - d / 2)
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and]
      constructor
      · intro _ _ h; cases h
      · intro _ _ h; cases h
    · rw [List.nodup_append]
      refine ⟨ihL.map (fun _ _ h => by injection h), ihR.map (fun _ _ h => by injection h), ?_⟩
      intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨a, _, rfl⟩; rcases hy with ⟨b, _, rfl⟩; cases hxy
termination_by d
decreasing_by all_goals omega

private noncomputable instance (d : ℕ) : Fintype (MidNode d) :=
  ⟨⟨MidNode.all d, MidNode.nodup_all d⟩, MidNode.mem_all⟩

private def MidNode.leafOf (d : ℕ) (_hd : 1 ≤ d) (p : Fin d) : MidNode d :=
  if h1 : d ≤ 1 then MidNode.leaf d h1
  else if hp : p.1 < d / 2 then MidNode.left (by omega) (MidNode.leafOf (d / 2) (by omega) ⟨p.1, hp⟩)
  else MidNode.right (by omega) (MidNode.leafOf (d - d / 2) (by omega) ⟨p.1 - d / 2, by omega⟩)
termination_by d
decreasing_by all_goals omega

private lemma MidNode.left_inj {d : ℕ} {hd : 2 ≤ d} {l₁ l₂ : MidNode (d / 2)}
    (h : MidNode.left hd l₁ = MidNode.left hd l₂) : l₁ = l₂ := by
  injection h

private lemma MidNode.right_inj {d : ℕ} {hd : 2 ≤ d} {r₁ r₂ : MidNode (d - d / 2)}
    (h : MidNode.right hd r₁ = MidNode.right hd r₂) : r₁ = r₂ := by
  injection h

private lemma MidNode.leafOf_inj (d : ℕ) (hd : 1 ≤ d) : Function.Injective (MidNode.leafOf d hd) := by
  intro p₁ p₂ h
  unfold MidNode.leafOf at h
  by_cases h1 : d ≤ 1
  · apply Fin.ext; omega
  · rw [dif_neg h1, dif_neg h1] at h
    by_cases hp1 : p₁.1 < d / 2 <;> by_cases hp2 : p₂.1 < d / 2
    · rw [dif_pos hp1, dif_pos hp2] at h
      have hsub := MidNode.leafOf_inj (d / 2) (by omega) (MidNode.left_inj h)
      have hval := congrArg Fin.val hsub; dsimp only at hval
      exact Fin.ext hval
    · rw [dif_pos hp1, dif_neg hp2] at h; cases h
    · rw [dif_neg hp1, dif_pos hp2] at h; cases h
    · rw [dif_neg hp1, dif_neg hp2] at h
      have hsub := MidNode.leafOf_inj (d - d / 2) (by omega) (MidNode.right_inj h)
      have hval := congrArg Fin.val hsub; dsimp only at hval
      exact Fin.ext (by omega)
termination_by d
decreasing_by all_goals omega

private lemma MidNode.leafOf_w (d : ℕ) (hd : 1 ≤ d) (p : Fin d) : (MidNode.leafOf d hd p).w = 1 := by
  unfold MidNode.leafOf
  split_ifs with h1 hp
  · dsimp only [w]; omega
  · exact MidNode.leafOf_w (d / 2) (by omega) ⟨p.1, hp⟩
  · exact MidNode.leafOf_w (d - d / 2) (by omega) ⟨p.1 - d / 2, by omega⟩
termination_by d
decreasing_by all_goals omega

private def MidNode.isLeaf : {d : ℕ} → MidNode d → Bool
  | _, MidNode.leaf _ _ => true
  | _, MidNode.root _ _ => false
  | _, MidNode.left _ l => l.isLeaf
  | _, MidNode.right _ r => r.isLeaf

private def MidNode.leafPort : {d : ℕ} → (n : MidNode d) → n.isLeaf = true → ℕ
  | _, MidNode.leaf _ _, _ => 0
  | _, MidNode.root _ _, h => False.elim (by cases h)
  | _, MidNode.left _ l, h => l.leafPort h
  | d, MidNode.right _ r, h => d / 2 + r.leafPort h

private lemma MidNode.leafPort_lt {d : ℕ} (hd : 1 ≤ d) (n : MidNode d) (hl : n.isLeaf = true) :
    n.leafPort hl < d := by
  induction n with
  | leaf d _ => dsimp only [leafPort]; omega
  | root _ _ => cases hl
  | left h2 l ih =>
    have := ih (by omega) hl; dsimp only [leafPort]; omega
  | right h2 r ih =>
    have := ih (by omega) hl; dsimp only [leafPort]; omega

private lemma MidNode.leafOf_isLeaf (d : ℕ) (hd : 1 ≤ d) (p : Fin d) :
    (MidNode.leafOf d hd p).isLeaf = true := by
  unfold MidNode.leafOf
  split_ifs with h1 hp
  · rfl
  · exact MidNode.leafOf_isLeaf (d / 2) (by omega) ⟨p.1, hp⟩
  · exact MidNode.leafOf_isLeaf (d - d / 2) (by omega) ⟨p.1 - d / 2, by omega⟩
termination_by d
decreasing_by all_goals omega

private lemma MidNode.leafPort_leafOf (d : ℕ) (hd : 1 ≤ d) (p : Fin d) :
    (MidNode.leafOf d hd p).leafPort (MidNode.leafOf_isLeaf d hd p) = p.1 := by
  unfold MidNode.leafOf
  split_ifs with h1 hp
  · dsimp only [leafPort]; omega
  · exact MidNode.leafPort_leafOf (d / 2) (by omega) ⟨p.1, hp⟩
  · have ih := MidNode.leafPort_leafOf (d - d / 2) (by omega) ⟨p.1 - d / 2, by omega⟩
    dsimp only [leafPort] at ih ⊢; omega
termination_by d
decreasing_by all_goals omega

private lemma MidNode.leafOf_leafPort {d : ℕ} (hd : 1 ≤ d) (n : MidNode d) (hl : n.isLeaf = true) :
    MidNode.leafOf d hd ⟨n.leafPort hl, n.leafPort_lt hd hl⟩ = n := by
  induction n with
  | leaf d' h1 => unfold MidNode.leafOf; rw [dif_pos h1]
  | root _ _ => cases hl
  | @left d' h2 l ih =>
    unfold MidNode.leafOf
    have hlt : l.leafPort hl < d' / 2 := l.leafPort_lt (by omega) hl
    rw [dif_neg (by omega)]; dsimp only [leafPort]; simp only [hlt, ↓reduceDIte]
    congr 1; exact ih (by omega) hl
  | @right d' h2 r ih =>
    unfold MidNode.leafOf
    have hlt : r.leafPort hl < d' - d' / 2 := r.leafPort_lt (by omega) hl
    rw [dif_neg (by omega), dif_neg (by dsimp only [leafPort]; omega)]
    congr 1
    have hfin : (⟨(MidNode.right h2 r).leafPort hl - d' / 2, by dsimp only [leafPort]; omega⟩ : Fin (d' - d' / 2)) =
        ⟨r.leafPort hl, hlt⟩ := Fin.ext (by dsimp only [leafPort]; omega)
    rw [hfin]; exact ih (by omega) hl

private lemma two_pow_clog_le_two_mul (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases h1 : n = 1
  · subst h1; simp
  · have hpos : 0 < Nat.clog 2 n := by
      have : 1 < n := by omega
      exact Nat.clog_pos (by omega) this
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    omega

private lemma clog_half_le (d : ℕ) (h2 : 2 ≤ d) :
    Nat.clog 2 (d / 2) + 1 ≤ Nat.clog 2 d ∧ Nat.clog 2 (d - d / 2) + 1 ≤ Nat.clog 2 d := by
  have hpos : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by omega) (by omega)
  have hle : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by omega) d
  have hpow : 2 ^ Nat.clog 2 d = 2 * 2 ^ (Nat.clog 2 d - 1) := by
    conv_lhs => rw [show Nat.clog 2 d = (Nat.clog 2 d - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  have hL : d / 2 ≤ 2 ^ (Nat.clog 2 d - 1) := by omega
  have hR : d - d / 2 ≤ 2 ^ (Nat.clog 2 d - 1) := by omega
  have hcL : Nat.clog 2 (d / 2) ≤ Nat.clog 2 d - 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr hL
  have hcR : Nat.clog 2 (d - d / 2) ≤ Nat.clog 2 d - 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr hR
  omega

private lemma MidNode.sum_eq (d : ℕ) (f : MidNode d → ℕ) :
    (∑ n : MidNode d, f n) = ((MidNode.all d).map f).sum := rfl

private lemma MidNode.sum_stack_le (d : ℕ) (hd : 1 ≤ d) :
    (∑ n : MidNode d, 2 ^ Nat.clog 2 (2 * n.w)) ≤ 4 * d * (Nat.clog 2 d + 1) := by
  rw [MidNode.sum_eq]
  unfold MidNode.all
  split_ifs with h1
  · have hd1 : d = 1 := by omega
    subst hd1; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, w]
    have hc : Nat.clog 2 2 = 1 := by decide
    have hc1 : Nat.clog 2 1 = 0 := by decide
    rw [hc, hc1]; omega
  · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map]
    have hL_eq : ((MidNode.all (d / 2)).map ((fun n : MidNode d => 2 ^ Nat.clog 2 (2 * n.w)) ∘
        MidNode.left (by omega))).sum =
        ∑ n : MidNode (d / 2), 2 ^ Nat.clog 2 (2 * n.w) := rfl
    have hR_eq : ((MidNode.all (d - d / 2)).map ((fun n : MidNode d => 2 ^ Nat.clog 2 (2 * n.w)) ∘
        MidNode.right (by omega))).sum =
        ∑ n : MidNode (d - d / 2), 2 ^ Nat.clog 2 (2 * n.w) := rfl
    rw [hL_eq, hR_eq]
    have ihL := MidNode.sum_stack_le (d / 2) (by omega)
    have ihR := MidNode.sum_stack_le (d - d / 2) (by omega)
    have hroot : 2 ^ Nat.clog 2 (2 * (MidNode.root d (by omega)).w) ≤ 4 * d := by
      dsimp only [w]
      exact (two_pow_clog_le_two_mul (2 * d) (by omega)).trans (by omega)
    have ⟨hcL, hcR⟩ := clog_half_le d (by omega)
    have hL' : 4 * (d / 2) * (Nat.clog 2 (d / 2) + 1) ≤ 4 * (d / 2) * Nat.clog 2 d :=
      Nat.mul_le_mul_left _ hcL
    have hR' : 4 * (d - d / 2) * (Nat.clog 2 (d - d / 2) + 1) ≤ 4 * (d - d / 2) * Nat.clog 2 d :=
      Nat.mul_le_mul_left _ hcR
    have hcomb : 4 * (d / 2) * Nat.clog 2 d + 4 * (d - d / 2) * Nat.clog 2 d = 4 * d * Nat.clog 2 d := by
      rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
    have hgoal : 4 * d + 4 * d * Nat.clog 2 d = 4 * d * (Nat.clog 2 d + 1) := by
      rw [Nat.mul_add, mul_one, add_comm]
    omega
termination_by d
decreasing_by all_goals omega

private inductive MidEdge : ℕ → Type
  | rootL (d : ℕ) (hd : 2 ≤ d) : MidEdge d
  | rootR (d : ℕ) (hd : 2 ≤ d) : MidEdge d
  | inL {d : ℕ} (hd : 2 ≤ d) : MidEdge (d / 2) → MidEdge d
  | inR {d : ℕ} (hd : 2 ≤ d) : MidEdge (d - d / 2) → MidEdge d
  deriving DecidableEq

private def MidEdge.src : {d : ℕ} → MidEdge d → MidNode d
  | _, MidEdge.rootL d hd => MidNode.root d hd
  | _, MidEdge.rootR d hd => MidNode.root d hd
  | _, MidEdge.inL hd e => MidNode.left hd e.src
  | _, MidEdge.inR hd e => MidNode.right hd e.src

private def MidEdge.dst : {d : ℕ} → MidEdge d → MidNode d
  | _, MidEdge.rootL d hd => MidNode.left hd (MidNode.rootOf (d / 2))
  | _, MidEdge.rootR d hd => MidNode.right hd (MidNode.rootOf (d - d / 2))
  | _, MidEdge.inL hd e => MidNode.left hd e.dst
  | _, MidEdge.inR hd e => MidNode.right hd e.dst

private def MidEdge.w : {d : ℕ} → MidEdge d → ℕ
  | _, MidEdge.rootL d _ => d / 2
  | _, MidEdge.rootR d _ => d - d / 2
  | _, MidEdge.inL _ e => e.w
  | _, MidEdge.inR _ e => e.w

private def MidEdge.all (d : ℕ) : List (MidEdge d) :=
  if hd : d ≤ 1 then []
  else MidEdge.rootL d (by omega) :: MidEdge.rootR d (by omega) ::
    ((MidEdge.all (d / 2)).map (MidEdge.inL (by omega)) ++
     (MidEdge.all (d - d / 2)).map (MidEdge.inR (by omega)))
termination_by d
decreasing_by all_goals omega

private lemma MidEdge.mem_all {d : ℕ} (e : MidEdge d) : e ∈ MidEdge.all d := by
  induction e with
  | rootL d hd => unfold MidEdge.all; rw [dif_neg (by omega)]; exact List.mem_cons_self
  | rootR d hd =>
    unfold MidEdge.all; rw [dif_neg (by omega)]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  | inL hd e ih =>
    unfold MidEdge.all; rw [dif_neg (by omega)]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem ih)))
  | inR hd e ih =>
    unfold MidEdge.all; rw [dif_neg (by omega)]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem ih)))

private lemma MidEdge.inL_inj {d : ℕ} {hd : 2 ≤ d} {e₁ e₂ : MidEdge (d / 2)}
    (h : MidEdge.inL hd e₁ = MidEdge.inL hd e₂) : e₁ = e₂ := by
  injection h

private lemma MidEdge.inR_inj {d : ℕ} {hd : 2 ≤ d} {e₁ e₂ : MidEdge (d - d / 2)}
    (h : MidEdge.inR hd e₁ = MidEdge.inR hd e₂) : e₁ = e₂ := by
  injection h

private lemma MidEdge.nodup_all (d : ℕ) : (MidEdge.all d).Nodup := by
  unfold MidEdge.all
  split_ifs with hd
  · exact List.nodup_nil
  · have ihL := MidEdge.nodup_all (d / 2)
    have ihR := MidEdge.nodup_all (d - d / 2)
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_append, List.mem_map, not_or, not_exists, not_and]
      constructor
      · intro h; cases h
      · constructor <;> (intro _ _ h; cases h)
    · simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and]
      constructor <;> (intro _ _ h; cases h)
    · rw [List.nodup_append]
      refine ⟨ihL.map (fun _ _ h => MidEdge.inL_inj h), ihR.map (fun _ _ h => MidEdge.inR_inj h), ?_⟩
      intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨a, _, rfl⟩; rcases hy with ⟨b, _, rfl⟩; cases hxy
termination_by d
decreasing_by all_goals omega

private noncomputable instance (d : ℕ) : Fintype (MidEdge d) :=
  ⟨⟨MidEdge.all d, MidEdge.nodup_all d⟩, MidEdge.mem_all⟩

private lemma MidEdge.src_ne_dst {d : ℕ} (e : MidEdge d) : e.src ≠ e.dst := by
  induction e with
  | rootL _ _ => intro h; cases h
  | rootR _ _ => intro h; cases h
  | inL _ _ ih => intro h; exact ih (MidNode.left_inj h)
  | inR _ _ ih => intro h; exact ih (MidNode.right_inj h)

private lemma MidEdge.dst_ne_rootOf {d : ℕ} (e : MidEdge d) : e.dst ≠ MidNode.rootOf d := by
  cases e with
  | rootL d hd =>
    intro h; dsimp only [dst] at h; rw [show MidNode.rootOf d = MidNode.root d hd from dif_neg (by omega)] at h
    cases h
  | rootR d hd =>
    intro h; dsimp only [dst] at h; rw [show MidNode.rootOf d = MidNode.root d hd from dif_neg (by omega)] at h
    cases h
  | inL hd _ =>
    intro h; dsimp only [dst] at h; rw [show MidNode.rootOf d = MidNode.root d hd from dif_neg (by omega)] at h
    cases h
  | inR hd _ =>
    intro h; dsimp only [dst] at h; rw [show MidNode.rootOf d = MidNode.root d hd from dif_neg (by omega)] at h
    cases h

private lemma MidEdge.dst_w_eq {d : ℕ} (e : MidEdge d) : e.dst.w = e.w := by
  induction e with
  | rootL d hd => dsimp only [dst, MidNode.w, w]; exact MidNode.rootOf_w (d / 2)
  | rootR d hd => dsimp only [dst, MidNode.w, w]; exact MidNode.rootOf_w (d - d / 2)
  | inL _ _ ih => exact ih
  | inR _ _ ih => exact ih

private lemma clog_diff_le_two_of_ratio {a b : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (h1 : b ≤ a) (h2 : a ≤ 4 * b) :
    Nat.clog 2 a ≤ Nat.clog 2 b + 2 ∧ Nat.clog 2 b ≤ Nat.clog 2 a + 2 := by
  have hb_le : b ≤ 2 ^ Nat.clog 2 b := Nat.le_pow_clog (by omega) b
  have ha_le : a ≤ 2 ^ (Nat.clog 2 b + 2) := by rw [pow_add]; omega
  have hc1 : Nat.clog 2 a ≤ Nat.clog 2 b + 2 := (Nat.clog_le_iff_le_pow (by omega)).mpr ha_le
  have hc2 : Nat.clog 2 b ≤ Nat.clog 2 a := Nat.clog_mono_right 2 h1
  omega

private lemma MidEdge.clog_diff_le_two {d : ℕ} (e : MidEdge d) :
    Nat.clog 2 (2 * e.src.w) ≤ Nat.clog 2 (2 * e.dst.w) + 2 ∧
    Nat.clog 2 (2 * e.dst.w) ≤ Nat.clog 2 (2 * e.src.w) + 2 := by
  induction e with
  | rootL d hd =>
    dsimp only [src, dst, MidNode.w]; rw [MidNode.rootOf_w]
    exact clog_diff_le_two_of_ratio (by omega) (by omega) (by omega) (by omega)
  | rootR d hd =>
    dsimp only [src, dst, MidNode.w]; rw [MidNode.rootOf_w]
    exact clog_diff_le_two_of_ratio (by omega) (by omega) (by omega) (by omega)
  | inL _ _ ih => exact ih
  | inR _ _ ih => exact ih

private def MidNode.parentEdge : {d : ℕ} → (n : MidNode d) → n ≠ MidNode.rootOf d →
    { e : MidEdge d // e.dst = n }
  | d, MidNode.leaf _ h1, hne =>
    False.elim (hne (by dsimp only [rootOf]; rw [dif_pos h1]))
  | d, MidNode.root _ h2, hne =>
    False.elim (hne (by dsimp only [rootOf]; rw [dif_neg (by omega)]))
  | d, MidNode.left h2 l, _ =>
    if hl : l = MidNode.rootOf (d / 2) then
      ⟨MidEdge.rootL d h2, by dsimp only [MidEdge.dst]; rw [hl]⟩
    else
      let pe := l.parentEdge hl
      ⟨MidEdge.inL h2 pe.1, by dsimp only [MidEdge.dst]; rw [pe.2]⟩
  | d, MidNode.right h2 r, _ =>
    if hr : r = MidNode.rootOf (d - d / 2) then
      ⟨MidEdge.rootR d h2, by dsimp only [MidEdge.dst]; rw [hr]⟩
    else
      let pe := r.parentEdge hr
      ⟨MidEdge.inR h2 pe.1, by dsimp only [MidEdge.dst]; rw [pe.2]⟩

private lemma MidEdge.eq_parentEdge {d : ℕ} (e : MidEdge d) :
    e = (e.dst.parentEdge e.dst_ne_rootOf).1 := by
  induction e with
  | rootL d hd => dsimp only [dst, MidNode.parentEdge]; rw [dif_pos rfl]
  | rootR d hd => dsimp only [dst, MidNode.parentEdge]; rw [dif_pos rfl]
  | inL hd e ih =>
    dsimp only [dst, MidNode.parentEdge]
    rw [dif_neg e.dst_ne_rootOf]; congr 1
  | inR hd e ih =>
    dsimp only [dst, MidNode.parentEdge]
    rw [dif_neg e.dst_ne_rootOf]; congr 1

private def MidNode.childEdges : {d : ℕ} → (n : MidNode d) → n.isLeaf = false →
    { p : MidEdge d × MidEdge d // p.1.src = n ∧ p.2.src = n ∧ p.1.w = n.wL ∧ p.2.w = n.wR ∧ p.1 ≠ p.2 }
  | _, MidNode.leaf _ _, h => False.elim (by cases h)
  | d, MidNode.root _ h2, _ =>
    ⟨(MidEdge.rootL d h2, MidEdge.rootR d h2), rfl, rfl, rfl, rfl, fun h => by cases h⟩
  | _, MidNode.left h2 l, h =>
    let ce := l.childEdges h
    ⟨(MidEdge.inL h2 ce.1.1, MidEdge.inL h2 ce.1.2),
      by dsimp only [MidEdge.src]; rw [ce.2.1],
      by dsimp only [MidEdge.src]; rw [ce.2.2.1],
      ce.2.2.2.1, ce.2.2.2.2.1,
      fun he => ce.2.2.2.2.2 (by injection he)⟩
  | _, MidNode.right h2 r, h =>
    let ce := r.childEdges h
    ⟨(MidEdge.inR h2 ce.1.1, MidEdge.inR h2 ce.1.2),
      by dsimp only [MidEdge.src]; rw [ce.2.1],
      by dsimp only [MidEdge.src]; rw [ce.2.2.1],
      ce.2.2.2.1, ce.2.2.2.2.1,
      fun he => ce.2.2.2.2.2 (by injection he)⟩

private lemma MidEdge.src_isLeaf_false {d : ℕ} (e : MidEdge d) : e.src.isLeaf = false := by
  induction e with
  | rootL _ _ => rfl
  | rootR _ _ => rfl
  | inL _ _ ih => exact ih
  | inR _ _ ih => exact ih

private lemma MidEdge.eq_childEdges {d : ℕ} (e : MidEdge d) :
    e = (e.src.childEdges e.src_isLeaf_false).1.1 ∨
    e = (e.src.childEdges e.src_isLeaf_false).1.2 := by
  induction e with
  | rootL _ _ => left; rfl
  | rootR _ _ => right; rfl
  | inL _ _ ih =>
    rcases ih with h | h
    · left; dsimp only [src, MidNode.childEdges]; exact congrArg _ h
    · right; dsimp only [src, MidNode.childEdges]; exact congrArg _ h
  | inR _ _ ih =>
    rcases ih with h | h
    · left; dsimp only [src, MidNode.childEdges]; exact congrArg _ h
    · right; dsimp only [src, MidNode.childEdges]; exact congrArg _ h

/-- Exact 1-copy relay-tree evaluation collapse (`relaySplitTab K 0`). -/
private def midNodeBits {d : ℕ} (hd : 1 ≤ d)
    (topVal leafVal : Fin d → Bool)
    (assign : (e : MidEdge d) → Fin e.w → Bool)
    (n : MidNode d) : Fin (2 * (n.wL + n.wR)) → Bool := fun q =>
  if h1 : q.1 < n.w then
    if hrt : n = MidNode.rootOf d then
      topVal ⟨q.1, Nat.lt_of_lt_of_eq h1 (by rw [hrt, MidNode.rootOf_w])⟩
    else
      let pe := n.parentEdge hrt
      assign pe.1 ⟨q.1, Nat.lt_of_lt_of_eq h1 (by rw [← pe.1.dst_w_eq, pe.2])⟩
  else
    if hlf : n.isLeaf = true then
      leafVal ⟨n.leafPort hlf, n.leafPort_lt hd hlf⟩
    else
      let ce := n.childEdges (Bool.eq_false_iff.mpr hlf)
      if h2 : q.1 < n.w + n.wL then
        assign ce.1.1 ⟨q.1 - n.w, by rw [ce.2.2.2.1]; omega⟩
      else
        assign ce.1.2 ⟨q.1 - n.w - n.wL, by
          have := q.2; have := n.wL_add_wR; rw [ce.2.2.2.2.1]; omega⟩

private lemma midNodeBits_root_eval (K : Type) [Field K] {d : ℕ} (hd : 1 ≤ d) (h2 : 2 ≤ d)
    (topVal leafVal : Fin d → Bool) (assign : (e : MidEdge d) → Fin e.w → Bool) :
    relaySplitTab K 0 (MidNode.root d h2).wL (MidNode.root d h2).wR
      (midNodeBits hd topVal leafVal assign (MidNode.root d h2)) =
    if (∀ j : Fin (d / 2), topVal ⟨j.1, by omega⟩ = assign (MidEdge.rootL d h2) j) ∧
       (∀ j : Fin (d - d / 2), topVal ⟨d / 2 + j.1, by omega⟩ = assign (MidEdge.rootR d h2) j)
    then 1 else 0 := by
  rw [relaySplitTab_zero_eq]
  congr 1; apply propext
  have hrt : MidNode.root d h2 = MidNode.rootOf d := by dsimp only [MidNode.rootOf]; rw [dif_neg (by omega)]
  have hbitL1 : ∀ j : Fin (d / 2),
      midNodeBits hd topVal leafVal assign (MidNode.root d h2) ⟨j.1, by dsimp [MidNode.wL, MidNode.wR]; omega⟩ =
      topVal ⟨j.1, by omega⟩ := fun j => by
    dsimp only [midNodeBits]; rw [dif_pos (by dsimp [MidNode.w]; omega), dif_pos hrt]
  have hbitL2 : ∀ j : Fin (d / 2),
      midNodeBits hd topVal leafVal assign (MidNode.root d h2)
        ⟨(MidNode.root d h2).wL + (MidNode.root d h2).wR + j.1, by dsimp [MidNode.wL, MidNode.wR]; omega⟩ =
      assign (MidEdge.rootL d h2) j := fun j => by
    dsimp only [midNodeBits]
    rw [dif_neg (by dsimp [MidNode.w, MidNode.wL, MidNode.wR]; omega),
      dif_neg (by dsimp [MidNode.isLeaf]; decide), dif_pos (by dsimp [MidNode.w, MidNode.wL, MidNode.wR]; omega)]
    dsimp only [MidNode.childEdges]
    congr 1; apply Fin.ext; dsimp only [MidNode.w, MidNode.wL, MidNode.wR]; omega
  have hbitR1 : ∀ j : Fin (d - d / 2),
      midNodeBits hd topVal leafVal assign (MidNode.root d h2)
        ⟨(MidNode.root d h2).wL + j.1, by dsimp [MidNode.wL, MidNode.wR]; omega⟩ =
      topVal ⟨d / 2 + j.1, by omega⟩ := fun j => by
    dsimp only [midNodeBits]; rw [dif_pos (by dsimp [MidNode.w, MidNode.wL]; omega), dif_pos hrt]; rfl
  have hbitR2 : ∀ j : Fin (d - d / 2),
      midNodeBits hd topVal leafVal assign (MidNode.root d h2)
        ⟨(MidNode.root d h2).wL + (MidNode.root d h2).wR + (MidNode.root d h2).wL + j.1,
          by dsimp [MidNode.wL, MidNode.wR]; omega⟩ =
      assign (MidEdge.rootR d h2) j := fun j => by
    dsimp only [midNodeBits]
    rw [dif_neg (by dsimp [MidNode.w, MidNode.wL, MidNode.wR]; omega),
      dif_neg (by dsimp [MidNode.isLeaf]; decide), dif_neg (by dsimp [MidNode.w, MidNode.wL, MidNode.wR]; omega)]
    dsimp only [MidNode.childEdges]
    congr 1; apply Fin.ext; dsimp only [MidNode.w, MidNode.wL, MidNode.wR]; omega
  constructor
  · rintro ⟨hL, hR⟩; exact ⟨fun j => by rw [← hbitL1 j, ← hbitL2 j]; exact hL j,
      fun j => by rw [← hbitR1 j, ← hbitR2 j]; exact hR j⟩
  · rintro ⟨hL, hR⟩; exact ⟨fun j => by rw [hbitL1 j, hbitL2 j]; exact hL j,
      fun j => by rw [hbitR1 j, hbitR2 j]; exact hR j⟩

private lemma dep_fun_congr {α : Type*} {w : α → ℕ} {β : Type*}
    (f : (a : α) → Fin (w a) → β) {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ : Fin (w a₁)} {b₂ : Fin (w a₂)} (hb : b₁.1 = b₂.1) :
    f a₁ b₁ = f a₂ b₂ := by
  subst ha; congr 1; exact Fin.ext hb

private lemma midNodeBits_left {d : ℕ} (hd : 1 ≤ d) (h2 : 2 ≤ d)
    (topVal leafVal : Fin d → Bool) (assign : (e : MidEdge d) → Fin e.w → Bool)
    (l : MidNode (d / 2))
    (q1 : Fin (2 * ((MidNode.left h2 l).wL + (MidNode.left h2 l).wR)))
    (q2 : Fin (2 * (l.wL + l.wR))) (hq : q1.1 = q2.1) :
    midNodeBits hd topVal leafVal assign (MidNode.left h2 l) q1 =
    midNodeBits (d := d / 2) (by omega) (assign (MidEdge.rootL d h2))
      (fun j => leafVal ⟨j.1, by omega⟩) (fun e => assign (MidEdge.inL h2 e)) l q2 := by
  unfold midNodeBits
  have hne : MidNode.left h2 l ≠ MidNode.rootOf d := by
    intro h; rw [show MidNode.rootOf d = MidNode.root d h2 from dif_neg (by omega)] at h; cases h
  by_cases h1 : q2.1 < l.w
  · have h1' : q1.1 < (MidNode.left h2 l).w := by change q1.1 < l.w; rw [hq]; exact h1
    rw [dif_pos h1', dif_pos h1, dif_neg hne]
    by_cases hrl : l = MidNode.rootOf (d / 2)
    · rw [dif_pos hrl]
      exact dep_fun_congr assign (by dsimp only [MidNode.parentEdge]; rw [dif_pos hrl]) hq
    · rw [dif_neg hrl]
      exact dep_fun_congr assign (by dsimp only [MidNode.parentEdge]; rw [dif_neg hrl]) hq
  · have h1' : ¬q1.1 < (MidNode.left h2 l).w := by change ¬q1.1 < l.w; rw [hq]; exact h1
    rw [dif_neg h1', dif_neg h1]
    by_cases hlf : l.isLeaf = true
    · have hlf' : (MidNode.left h2 l).isLeaf = true := hlf
      rw [dif_pos hlf', dif_pos hlf]; rfl
    · have hlf' : (MidNode.left h2 l).isLeaf ≠ true := hlf
      rw [dif_neg hlf', dif_neg hlf]
      by_cases h2' : q2.1 < l.w + l.wL
      · have h2'' : q1.1 < (MidNode.left h2 l).w + (MidNode.left h2 l).wL := by
          change q1.1 < l.w + l.wL; rw [hq]; exact h2'
        rw [dif_pos h2'', dif_pos h2']; dsimp only [MidNode.childEdges, MidNode.w]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · have h2'' : ¬q1.1 < (MidNode.left h2 l).w + (MidNode.left h2 l).wL := by
          change ¬q1.1 < l.w + l.wL; rw [hq]; exact h2'
        rw [dif_neg h2'', dif_neg h2']; dsimp only [MidNode.childEdges, MidNode.w, MidNode.wL]
        congr 1; exact Fin.ext (by dsimp only; omega)

private lemma midNodeBits_right {d : ℕ} (hd : 1 ≤ d) (h2 : 2 ≤ d)
    (topVal leafVal : Fin d → Bool) (assign : (e : MidEdge d) → Fin e.w → Bool)
    (r : MidNode (d - d / 2))
    (q1 : Fin (2 * ((MidNode.right h2 r).wL + (MidNode.right h2 r).wR)))
    (q2 : Fin (2 * (r.wL + r.wR))) (hq : q1.1 = q2.1) :
    midNodeBits hd topVal leafVal assign (MidNode.right h2 r) q1 =
    midNodeBits (d := d - d / 2) (by omega) (assign (MidEdge.rootR d h2))
      (fun j => leafVal ⟨d / 2 + j.1, by omega⟩) (fun e => assign (MidEdge.inR h2 e)) r q2 := by
  unfold midNodeBits
  have hne : MidNode.right h2 r ≠ MidNode.rootOf d := by
    intro h; rw [show MidNode.rootOf d = MidNode.root d h2 from dif_neg (by omega)] at h; cases h
  by_cases h1 : q2.1 < r.w
  · have h1' : q1.1 < (MidNode.right h2 r).w := by change q1.1 < r.w; rw [hq]; exact h1
    rw [dif_pos h1', dif_pos h1, dif_neg hne]
    by_cases hrr : r = MidNode.rootOf (d - d / 2)
    · rw [dif_pos hrr]
      exact dep_fun_congr assign (by dsimp only [MidNode.parentEdge]; rw [dif_pos hrr]) hq
    · rw [dif_neg hrr]
      exact dep_fun_congr assign (by dsimp only [MidNode.parentEdge]; rw [dif_neg hrr]) hq
  · have h1' : ¬q1.1 < (MidNode.right h2 r).w := by change ¬q1.1 < r.w; rw [hq]; exact h1
    rw [dif_neg h1', dif_neg h1]
    by_cases hlf : r.isLeaf = true
    · have hlf' : (MidNode.right h2 r).isLeaf = true := hlf
      rw [dif_pos hlf', dif_pos hlf]; rfl
    · have hlf' : (MidNode.right h2 r).isLeaf ≠ true := hlf
      rw [dif_neg hlf', dif_neg hlf]
      by_cases h2' : q2.1 < r.w + r.wL
      · have h2'' : q1.1 < (MidNode.right h2 r).w + (MidNode.right h2 r).wL := by
          change q1.1 < r.w + r.wL; rw [hq]; exact h2'
        rw [dif_pos h2'', dif_pos h2']; dsimp only [MidNode.childEdges, MidNode.w]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · have h2'' : ¬q1.1 < (MidNode.right h2 r).w + (MidNode.right h2 r).wL := by
          change ¬q1.1 < r.w + r.wL; rw [hq]; exact h2'
        rw [dif_neg h2'', dif_neg h2']; dsimp only [MidNode.childEdges, MidNode.w, MidNode.wL]
        congr 1; exact Fin.ext (by dsimp only; omega)

private lemma midTree_eval (K : Type) [Field K] (d : ℕ) (hd : 1 ≤ d)
    (topVal leafVal : Fin d → Bool) :
    (∑ assign : (e : MidEdge d) → Fin e.w → Bool,
      ∏ n : MidNode d, relaySplitTab K 0 n.wL n.wR (midNodeBits hd topVal leafVal assign n)) =
    if topVal = leafVal then 1 else 0 := by
  by_cases h1 : d ≤ 1
  · have hd1 : d = 1 := by omega
    subst hd1
    have hE0 : IsEmpty (MidEdge 1) := ⟨fun e => by cases e <;> omega⟩
    have hN1 : ∀ n : MidNode 1, n = MidNode.leaf 1 le_rfl := fun n => by cases n <;> first | rfl | omega
    have hsum : (∑ assign : (e : MidEdge 1) → Fin e.w → Bool,
        ∏ n : MidNode 1, relaySplitTab K 0 n.wL n.wR (midNodeBits le_rfl topVal leafVal assign n)) =
        relaySplitTab K 0 (MidNode.leaf 1 le_rfl).wL (MidNode.leaf 1 le_rfl).wR
          (midNodeBits le_rfl topVal leafVal (fun e => hE0.elim e) (MidNode.leaf 1 le_rfl)) := by
      rw [Finset.sum_eq_single (fun e => hE0.elim e)]
      · rw [Finset.prod_eq_single (MidNode.leaf 1 le_rfl)]
        · intro n _ hn; exact absurd (hN1 n) hn
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro f _ hf; exfalso; apply hf; funext e; exact hE0.elim e
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, relaySplitTab_zero_eq]
    congr 1; apply propext; constructor
    · rintro ⟨hL, _⟩; funext j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hj
      have h0 := hL ⟨0, Nat.zero_lt_one⟩
      dsimp only [midNodeBits, MidNode.w, MidNode.wL, MidNode.wR, MidNode.rootOf, MidNode.isLeaf, MidNode.leafPort] at h0
      simpa using h0
    · intro heq; subst heq; refine ⟨fun j => ?_, fun j => Fin.elim0 j⟩
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
      subst hj
      dsimp only [midNodeBits, MidNode.w, MidNode.wL, MidNode.wR, MidNode.rootOf, MidNode.isLeaf, MidNode.leafPort]
      simp
  · have h2 : 2 ≤ d := by omega
    let eNode : MidNode d ≃ Unit ⊕ MidNode (d / 2) ⊕ MidNode (d - d / 2) :=
      { toFun := fun n => match n with
          | MidNode.leaf _ hl => False.elim (by omega)
          | MidNode.root _ _ => Sum.inl ()
          | MidNode.left _ l => Sum.inr (Sum.inl l)
          | MidNode.right _ r => Sum.inr (Sum.inr r)
        invFun := fun s => match s with
          | Sum.inl () => MidNode.root d h2
          | Sum.inr (Sum.inl l) => MidNode.left h2 l
          | Sum.inr (Sum.inr r) => MidNode.right h2 r
        left_inv := fun n => by cases n with | leaf _ hl => omega | _ => rfl
        right_inv := fun s => by rcases s with ⟨⟩ | l | r <;> rfl }
    let eAssign : ((e : MidEdge d) → Fin e.w → Bool) ≃
        ((Fin (d / 2) → Bool) × (Fin (d - d / 2) → Bool)) ×
        (((e : MidEdge (d / 2)) → Fin e.w → Bool) ×
         ((e : MidEdge (d - d / 2)) → Fin e.w → Bool)) :=
      { toFun := fun a =>
          ((a (MidEdge.rootL d h2), a (MidEdge.rootR d h2)),
           (fun e => a (MidEdge.inL h2 e), fun e => a (MidEdge.inR h2 e)))
        invFun := fun p e => match e with
          | MidEdge.rootL _ _ => p.1.1
          | MidEdge.rootR _ _ => p.1.2
          | MidEdge.inL _ e' => p.2.1 e'
          | MidEdge.inR _ e' => p.2.2 e'
        left_inv := fun a => by funext e b; cases e <;> rfl
        right_inv := fun p => by rcases p with ⟨⟨aL, aR⟩, ⟨asL, asR⟩⟩; rfl }
    rw [← Fintype.sum_equiv eAssign.symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    let leafL : Fin (d / 2) → Bool := fun j => leafVal ⟨j.1, by omega⟩
    let leafR : Fin (d - d / 2) → Bool := fun j => leafVal ⟨d / 2 + j.1, by omega⟩
    have hprod : ∀ (aL : Fin (d / 2) → Bool) (aR : Fin (d - d / 2) → Bool)
        (asL : (e : MidEdge (d / 2)) → Fin e.w → Bool)
        (asR : (e : MidEdge (d - d / 2)) → Fin e.w → Bool),
        (∏ n : MidNode d, relaySplitTab K 0 n.wL n.wR
          (midNodeBits hd topVal leafVal (eAssign.symm ((aL, aR), (asL, asR))) n)) =
        (if (∀ j : Fin (d / 2), topVal ⟨j.1, by omega⟩ = aL j) ∧
            (∀ j : Fin (d - d / 2), topVal ⟨d / 2 + j.1, by omega⟩ = aR j) then (1 : K) else 0) *
        (∏ l : MidNode (d / 2), relaySplitTab K 0 l.wL l.wR (midNodeBits (by omega) aL leafL asL l)) *
        (∏ r : MidNode (d - d / 2), relaySplitTab K 0 r.wL r.wR (midNodeBits (by omega) aR leafR asR r)) := by
      intro aL aR asL asR
      rw [← Fintype.prod_equiv eNode.symm _ _ (fun _ => rfl)]
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, ← mul_assoc]
      congr 1
      · congr 1
        · change relaySplitTab K 0 (MidNode.root d h2).wL (MidNode.root d h2).wR
              (midNodeBits hd topVal leafVal (eAssign.symm ((aL, aR), (asL, asR))) (MidNode.root d h2)) = _
          rw [midNodeBits_root_eval K hd h2 topVal leafVal (eAssign.symm ((aL, aR), (asL, asR)))]
          congr 1
        · refine Finset.prod_congr rfl fun l _ => ?_
          change relaySplitTab K 0 l.wL l.wR
              (fun q : Fin (2 * (l.wL + l.wR)) =>
                midNodeBits hd topVal leafVal (eAssign.symm ((aL, aR), (asL, asR))) (MidNode.left h2 l) q) = _
          congr 1; funext q
          exact midNodeBits_left hd h2 topVal leafVal (eAssign.symm ((aL, aR), (asL, asR))) l q q rfl
      · refine Finset.prod_congr rfl fun r _ => ?_
        change relaySplitTab K 0 r.wL r.wR
            (fun q : Fin (2 * (r.wL + r.wR)) =>
              midNodeBits hd topVal leafVal (eAssign.symm ((aL, aR), (asL, asR))) (MidNode.right h2 r) q) = _
        congr 1; funext q
        exact midNodeBits_right hd h2 topVal leafVal (eAssign.symm ((aL, aR), (asL, asR))) r q q rfl
    simp_rw [hprod]
    have hfactor : ∀ aL aR,
        (∑ asL : (e : MidEdge (d / 2)) → Fin e.w → Bool,
         ∑ asR : (e : MidEdge (d - d / 2)) → Fin e.w → Bool,
          (if (∀ j : Fin (d / 2), topVal ⟨j.1, by omega⟩ = aL j) ∧
              (∀ j : Fin (d - d / 2), topVal ⟨d / 2 + j.1, by omega⟩ = aR j) then (1 : K) else 0) *
          (∏ l : MidNode (d / 2), relaySplitTab K 0 l.wL l.wR (midNodeBits (by omega) aL leafL asL l)) *
          (∏ r : MidNode (d - d / 2), relaySplitTab K 0 r.wL r.wR (midNodeBits (by omega) aR leafR asR r))) =
        (if (∀ j : Fin (d / 2), topVal ⟨j.1, by omega⟩ = aL j) ∧
            (∀ j : Fin (d - d / 2), topVal ⟨d / 2 + j.1, by omega⟩ = aR j) then (1 : K) else 0) *
        (if aL = leafL then 1 else 0) * (if aR = leafR then 1 else 0) := by
      intro aL aR
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [midTree_eval K (d / 2) (by omega) aL leafL, midTree_eval K (d - d / 2) (by omega) aR leafR]
    simp_rw [hfactor]
    rw [Finset.sum_eq_single leafL]
    · rw [Finset.sum_eq_single leafR]
      · simp only [↓reduceIte, mul_one]
        congr 1; apply propext; constructor
        · rintro ⟨hL, hR⟩; funext j
          by_cases hj : j.1 < d / 2
          · exact hL ⟨j.1, hj⟩
          · have := hR ⟨j.1 - d / 2, by omega⟩
            dsimp only [leafR] at this
            have heq : (⟨d / 2 + (j.1 - d / 2), by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
            rwa [heq] at this
        · intro heq; subst heq; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · intro aR _ hne; rw [if_neg hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro aL _ hne
      refine Finset.sum_eq_zero fun aR _ => ?_
      rw [if_neg hne, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
termination_by d
decreasing_by all_goals omega

/-! ### Section 1b: `Round0Data` and `round0_dyadic_stack` -/

private lemma psigma_fin_ext {α : Type*} {P : α → Prop} {w : α → ℕ}
    {x y : Σ' (a : α) (_ : P a), Fin (w a)}
    (ha : x.1 = y.1) (hb : x.2.2.1 = y.2.2.1) : x = y := by
  rcases x with ⟨a₁, h₁, b₁⟩; rcases y with ⟨a₂, h₂, b₂⟩
  dsimp only at ha hb; subst ha; cases Fin.ext hb; rfl

private lemma mul_add_div_right {a b c : ℕ} (hc : 0 < c) :
    (a * c + b) / c = a + b / c := by
  rw [mul_comm a c]; exact Nat.mul_add_div hc a b

private lemma MidNode.childEdges_src_eq {d : ℕ} (n : MidNode d) (h : n.isLeaf = false) :
    ((n.childEdges h).1.1.src.childEdges (n.childEdges h).1.1.src_isLeaf_false).1.1 = (n.childEdges h).1.1 ∧
    ((n.childEdges h).1.2.src.childEdges (n.childEdges h).1.2.src_isLeaf_false).1.1 = (n.childEdges h).1.1 := by
  have h1 := (n.childEdges h).2.1
  have h2 := (n.childEdges h).2.2.1
  constructor
  · generalize_proofs hp; revert hp; rw [h1]; intro; rfl
  · generalize_proofs hp; revert hp; rw [h2]; intro; rfl

private def r0BaseDeg {K : Type} [Field K] {nExt : ℕ} (N : TensorNet K nExt)
    (k : Fin N.numVerts ⊕ (ℕ × ℕ) ⊕ Unit) : ℕ :=
  match k with
  | Sum.inl v₀ => N.deg v₀
  | Sum.inr (Sum.inl (wL, wR)) => 2 * (wL + wR)
  | Sum.inr (Sum.inr ()) => 1

private def r0BaseTab {K : Type} [Field K] {nExt : ℕ} (N : TensorNet K nExt) :
    ∀ k : Fin N.numVerts ⊕ (ℕ × ℕ) ⊕ Unit, (Fin (r0BaseDeg N k) → Bool) → K := fun k =>
  match k with
  | Sum.inl v₀ => N.table v₀
  | Sum.inr (Sum.inl (wL, wR)) => relaySplitTab K 0 wL wR
  | Sum.inr (Sum.inr ()) => fun _ => 1

private structure Round0Data (K : Type) [Field K] where
  nExt : ℕ
  m : ℕ
  B_in : ℕ
  hm : 1 ≤ m
  hB : 1 ≤ B_in
  N : TensorNet K nExt
  hsize : N.size ≤ m
  hdeg : ∀ v : Fin N.numVerts, N.deg v ≤ B_in

namespace Round0Data

variable {K : Type} [Field K] (R : Round0Data K)

private abbrev c0 : ℕ := Nat.clog 2 (2 * R.B_in + 1)
private abbrev T_0 : ℕ := 2 ^ (R.c0 + 2)
private abbrev B_0 : ℕ := R.T_0 / 2

private lemma c0_ge_two : 2 ≤ R.c0 := by
  have hB := R.hB
  have h1 : 2 ^ 1 < 2 * R.B_in + 1 := by omega
  have hlt : 1 < R.c0 := (Nat.lt_clog_iff_pow_lt (by omega)).mpr h1
  omega

private lemma B_0_eq : R.B_0 = 2 ^ (R.c0 + 1) := by
  dsimp only [B_0, T_0]; rw [pow_succ]; omega

private lemma T_0_div_four : R.T_0 / 4 = 2 ^ R.c0 := by
  dsimp only [T_0]; rw [pow_add]; omega

private lemma two_B_in_le_pow_c0 : 2 * R.B_in ≤ 2 ^ R.c0 := by
  have := Nat.le_pow_clog (by omega : 1 < 2) (2 * R.B_in + 1)
  dsimp only [c0]; omega

private abbrev Port : Type := Σ v : Fin R.N.numVerts, Fin (R.N.deg v)

private noncomputable def extPorts (b : Fin R.nExt) : Finset R.Port :=
  Finset.univ.filter fun vp : R.Port => R.N.wire vp.1 vp.2 = Sum.inr b

private def extUsed (b : Fin R.nExt) : Prop := (R.extPorts b).Nonempty

private noncomputable def extPort (b : Fin R.nExt) (hb : R.extUsed b) : R.Port :=
  Classical.choose hb

private lemma extPort_mem (b : Fin R.nExt) (hb : R.extUsed b) : R.extPort b hb ∈ R.extPorts b :=
  Classical.choose_spec hb

private lemma extPort_wire (b : Fin R.nExt) (hb : R.extUsed b) :
    R.N.wire (R.extPort b hb).1 (R.extPort b hb).2 = Sum.inr b :=
  (Finset.mem_filter.mp (R.extPort_mem b hb)).2

private lemma extPort_unique (b : Fin R.nExt) (hb : R.extUsed b) (vp : R.Port)
    (hvp : R.N.wire vp.1 vp.2 = Sum.inr b) : vp = R.extPort b hb := by
  have hle : (R.extPorts b).card ≤ 1 := R.N.ext_deg_le_one b
  have hm1 : vp ∈ R.extPorts b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩
  have hm2 : R.extPort b hb ∈ R.extPorts b := R.extPort_mem b hb
  exact Finset.card_le_one.mp hle vp hm1 (R.extPort b hb) hm2

private noncomputable def intPorts (e : Fin R.N.numIntEdges) : Finset R.Port :=
  Finset.univ.filter fun vp : R.Port => R.N.wire vp.1 vp.2 = Sum.inl e

private lemma intPorts_card_le_two (e : Fin R.N.numIntEdges) : (R.intPorts e).card ≤ 2 :=
  R.N.int_deg_le_two e

private noncomputable def int1Port (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 1) : R.Port :=
  Classical.choose (Finset.card_eq_one.mp he)

private lemma int1Port_eq (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 1) :
    R.intPorts e = {R.int1Port e he} :=
  Classical.choose_spec (Finset.card_eq_one.mp he)

private lemma int1Port_wire (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 1) :
    R.N.wire (R.int1Port e he).1 (R.int1Port e he).2 = Sum.inl e := by
  have hm : R.int1Port e he ∈ R.intPorts e := by rw [R.int1Port_eq e he]; simp
  exact (Finset.mem_filter.mp hm).2

private lemma int1Port_unique (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 1)
    (vp : R.Port) (hvp : R.N.wire vp.1 vp.2 = Sum.inl e) : vp = R.int1Port e he := by
  have hm : vp ∈ R.intPorts e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩
  rw [R.int1Port_eq e he] at hm
  exact Finset.mem_singleton.mp hm

private noncomputable def int2Pair (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 2) :
    R.Port × R.Port :=
  let h := Finset.card_eq_two.mp he
  (h.choose, h.choose_spec.choose)

private lemma int2Pair_ne (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 2) :
    (R.int2Pair e he).1 ≠ (R.int2Pair e he).2 :=
  (Finset.card_eq_two.mp he).choose_spec.choose_spec.1

private lemma int2Pair_eq (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 2) :
    R.intPorts e = {(R.int2Pair e he).1, (R.int2Pair e he).2} :=
  (Finset.card_eq_two.mp he).choose_spec.choose_spec.2

private lemma int2Pair_wire1 (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 2) :
    R.N.wire (R.int2Pair e he).1.1 (R.int2Pair e he).1.2 = Sum.inl e := by
  have hm : (R.int2Pair e he).1 ∈ R.intPorts e := by rw [R.int2Pair_eq e he]; simp
  exact (Finset.mem_filter.mp hm).2

private lemma int2Pair_wire2 (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 2) :
    R.N.wire (R.int2Pair e he).2.1 (R.int2Pair e he).2.2 = Sum.inl e := by
  have hm : (R.int2Pair e he).2 ∈ R.intPorts e := by rw [R.int2Pair_eq e he]; simp
  exact (Finset.mem_filter.mp hm).2

private lemma int2Pair_mem (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 2)
    (vp : R.Port) (hvp : R.N.wire vp.1 vp.2 = Sum.inl e) :
    vp = (R.int2Pair e he).1 ∨ vp = (R.int2Pair e he).2 := by
  have hm : vp ∈ R.intPorts e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩
  rw [R.int2Pair_eq e he] at hm
  exact Finset.mem_insert.mp hm |>.imp id Finset.mem_singleton.mp

private noncomputable def s_0 : K :=
  (∏ v : Fin R.N.numVerts,
    if h0 : R.N.deg v = 0 then R.N.table v (fun p => Fin.elim0 (p.cast h0)) else 1) *
  (∏ _e ∈ Finset.univ.filter (fun e : Fin R.N.numIntEdges => (R.intPorts e).card = 0), (2 : K))

private abbrev PosV : Type := { v : Fin R.N.numVerts // 1 ≤ R.N.deg v }

private abbrev BaseV : Type :=
  R.PosV ⊕
  (Σ v : R.PosV, MidNode (R.N.deg v.1)) ⊕
  { b : Fin R.nExt // R.extUsed b } ⊕
  { e : Fin R.N.numIntEdges // (R.intPorts e).card = 1 }

private abbrev BaseE : Type :=
  R.PosV ⊕
  (Σ v : R.PosV, MidEdge (R.N.deg v.1)) ⊕
  { b : Fin R.nExt // R.extUsed b } ⊕
  { e : Fin R.N.numIntEdges // (R.intPorts e).card = 1 } ⊕
  { e : Fin R.N.numIntEdges // (R.intPorts e).card = 2 }

private def mkOrig (v : Fin R.N.numVerts) (hv : 1 ≤ R.N.deg v) : R.BaseV :=
  Sum.inl ⟨v, hv⟩

private def mkRelay (v : Fin R.N.numVerts) (hv : 1 ≤ R.N.deg v) (n : MidNode (R.N.deg v)) : R.BaseV :=
  Sum.inr (Sum.inl ⟨⟨v, hv⟩, n⟩)

private def mkAnc (b : Fin R.nExt) (hb : R.extUsed b) : R.BaseV :=
  Sum.inr (Sum.inr (Sum.inl ⟨b, hb⟩))

private def mkCap (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 1) : R.BaseV :=
  Sum.inr (Sum.inr (Sum.inr ⟨e, he⟩))

private def mkRootE (v : Fin R.N.numVerts) (hv : 1 ≤ R.N.deg v) : R.BaseE :=
  Sum.inl ⟨v, hv⟩

private def mkTreeE (v : Fin R.N.numVerts) (hv : 1 ≤ R.N.deg v) (e : MidEdge (R.N.deg v)) : R.BaseE :=
  Sum.inr (Sum.inl ⟨⟨v, hv⟩, e⟩)

private def mkExtE (b : Fin R.nExt) (hb : R.extUsed b) : R.BaseE :=
  Sum.inr (Sum.inr (Sum.inl ⟨b, hb⟩))

private def mkInt1E (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 1) : R.BaseE :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨e, he⟩)))

private def mkInt2E (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 2) : R.BaseE :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨e, he⟩)))

private noncomputable def src1 : R.BaseE → R.BaseV
  | Sum.inl v => R.mkOrig v.1 v.2
  | Sum.inr (Sum.inl ⟨v, e⟩) => R.mkRelay v.1 v.2 e.src
  | Sum.inr (Sum.inr (Sum.inl b)) =>
      let vp := R.extPort b.1 b.2
      have hv : 1 ≤ R.N.deg vp.1 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by have := vp.2.2; omega))
      R.mkRelay vp.1 hv (MidNode.leafOf (R.N.deg vp.1) hv vp.2)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) =>
      let vp := R.int1Port e.1 e.2
      have hv : 1 ≤ R.N.deg vp.1 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by have := vp.2.2; omega))
      R.mkRelay vp.1 hv (MidNode.leafOf (R.N.deg vp.1) hv vp.2)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) =>
      let vp := (R.int2Pair e.1 e.2).1
      have hv : 1 ≤ R.N.deg vp.1 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by have := vp.2.2; omega))
      R.mkRelay vp.1 hv (MidNode.leafOf (R.N.deg vp.1) hv vp.2)

private noncomputable def dst1 : R.BaseE → R.BaseV
  | Sum.inl v => R.mkRelay v.1 v.2 (MidNode.rootOf (R.N.deg v.1))
  | Sum.inr (Sum.inl ⟨v, e⟩) => R.mkRelay v.1 v.2 e.dst
  | Sum.inr (Sum.inr (Sum.inl b)) => R.mkAnc b.1 b.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) => R.mkCap e.1 e.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) =>
      let vp := (R.int2Pair e.1 e.2).2
      have hv : 1 ≤ R.N.deg vp.1 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by have := vp.2.2; omega))
      R.mkRelay vp.1 hv (MidNode.leafOf (R.N.deg vp.1) hv vp.2)

private def w1 : R.BaseE → ℕ
  | Sum.inl v => R.N.deg v.1
  | Sum.inr (Sum.inl ⟨_, e⟩) => e.w
  | Sum.inr (Sum.inr (Sum.inl _)) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 1

private lemma w1_pos (e : R.BaseE) : 1 ≤ R.w1 e := by
  rcases e with v | ⟨v, e⟩ | b | e | e
  · exact v.2
  · dsimp only [w1]; rw [← e.dst_w_eq]; exact (e.dst.w_bounds v.2).1
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

private lemma relay_eq_unpack {v₁ v₂ : R.PosV} {n₁ : MidNode (R.N.deg v₁.1)} {n₂ : MidNode (R.N.deg v₂.1)}
    (h : R.mkRelay v₁.1 v₁.2 n₁ = R.mkRelay v₂.1 v₂.2 n₂) :
    v₁ = v₂ ∧ HEq n₁ n₂ := by
  dsimp only [mkRelay] at h
  injection h with h1; injection h1 with h2
  exact Sigma.ext_iff.mp h2

private lemma leaf_mkRelay_inj (vp₁ vp₂ : R.Port)
    (h₁ : 1 ≤ R.N.deg vp₁.1) (h₂ : 1 ≤ R.N.deg vp₂.1)
    (heq : R.mkRelay vp₁.1 h₁ (MidNode.leafOf (R.N.deg vp₁.1) h₁ vp₁.2) =
           R.mkRelay vp₂.1 h₂ (MidNode.leafOf (R.N.deg vp₂.1) h₂ vp₂.2)) :
    vp₁ = vp₂ := by
  rcases vp₁ with ⟨v₁, p₁⟩; rcases vp₂ with ⟨v₂, p₂⟩
  dsimp only at h₁ h₂ heq
  have ⟨hv, hn⟩ := R.relay_eq_unpack (v₁ := ⟨v₁, h₁⟩) (v₂ := ⟨v₂, h₂⟩) heq
  have hv' : v₁ = v₂ := congrArg Subtype.val hv
  subst hv'
  have hlf : MidNode.leafOf (R.N.deg v₁) h₁ p₁ = MidNode.leafOf (R.N.deg v₁) h₂ p₂ := eq_of_heq hn
  exact Sigma.ext rfl (heq_of_eq (MidNode.leafOf_inj (R.N.deg v₁) h₁ hlf))

private lemma leaf_mkRelay_of_eq (vp : R.Port) (v : R.PosV) (n : MidNode (R.N.deg v.1))
    (hvp : 1 ≤ R.N.deg vp.1)
    (heq : R.mkRelay vp.1 hvp (MidNode.leafOf (R.N.deg vp.1) hvp vp.2) = R.mkRelay v.1 v.2 n) :
    ∃ (hlf : n.isLeaf = true), n.w = 1 ∧ (⟨v.1, ⟨n.leafPort hlf, n.leafPort_lt v.2 hlf⟩⟩ : R.Port) = vp := by
  rcases vp with ⟨v', p'⟩
  dsimp only at hvp heq
  have ⟨hv, hn⟩ := R.relay_eq_unpack (v₁ := ⟨v', hvp⟩) (v₂ := v) heq
  cases hv; cases eq_of_heq hn
  refine ⟨MidNode.leafOf_isLeaf _ _ _, MidNode.leafOf_w _ _ _, ?_⟩
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (MidNode.leafPort_leafOf _ _ _)))

private lemma mkRelay_leaf_congr {vp₁ vp₂ : R.Port} (h : vp₁ = vp₂)
    (h₁ : 1 ≤ R.N.deg vp₁.1) (h₂ : 1 ≤ R.N.deg vp₂.1) :
    R.mkRelay vp₁.1 h₁ (MidNode.leafOf (R.N.deg vp₁.1) h₁ vp₁.2) =
    R.mkRelay vp₂.1 h₂ (MidNode.leafOf (R.N.deg vp₂.1) h₂ vp₂.2) := by
  subst h; rfl

private lemma src1_ne_dst1 (e : R.BaseE) : R.src1 e ≠ R.dst1 e := by
  rcases e with v | ⟨v, e⟩ | b | e | e
  · intro h; cases h
  · intro h; dsimp only [src1, dst1] at h
    exact e.src_ne_dst (eq_of_heq (R.relay_eq_unpack h).2)
  · intro h; cases h
  · intro h; cases h
  · intro h; dsimp only [src1, dst1] at h
    exact R.int2Pair_ne e.1 e.2 (R.leaf_mkRelay_inj _ _ _ _ h)

private def baseKind1 : R.BaseV → Fin R.N.numVerts ⊕ (ℕ × ℕ) ⊕ Unit
  | Sum.inl v => Sum.inl v.1
  | Sum.inr (Sum.inl ⟨_, n⟩) => Sum.inr (Sum.inl (n.wL, n.wR))
  | Sum.inr (Sum.inr (Sum.inl _)) => Sum.inr (Sum.inl (1, 0))
  | Sum.inr (Sum.inr (Sum.inr _)) => Sum.inr (Sum.inr ())

private abbrev baseDeg1 (u : R.BaseV) : ℕ := r0BaseDeg R.N (R.baseKind1 u)

private def extDeg1 : R.BaseV → ℕ
  | Sum.inr (Sum.inr (Sum.inl _)) => 1
  | _ => 0

private def isAnc1 : R.BaseV → Bool
  | Sum.inr (Sum.inr (Sum.inl _)) => true
  | _ => false

private lemma baseDeg1_eq_relay (v : R.PosV) (n : MidNode (R.N.deg v.1)) :
    R.baseDeg1 (R.mkRelay v.1 v.2 n) = 2 * n.w := by
  dsimp only [baseDeg1, r0BaseDeg, baseKind1, mkRelay]
  rw [n.wL_add_wR]

private lemma baseDeg1_bounds (u : R.BaseV) : 1 ≤ R.baseDeg1 u ∧ R.baseDeg1 u ≤ 2 * R.B_in := by
  have hB := R.hB
  rcases u with v | ⟨v, n⟩ | b | e
  · have := R.hdeg v.1; dsimp only [baseDeg1, r0BaseDeg, baseKind1]; have := v.2; omega
  · have hwb := n.w_bounds v.2; have := R.hdeg v.1
    rw [show R.baseDeg1 (Sum.inr (Sum.inl ⟨v, n⟩)) = 2 * n.w from R.baseDeg1_eq_relay v n]
    omega
  · dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega
  · dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega

private def k1 (u : R.BaseV) : ℕ := Nat.clog 2 (R.baseDeg1 u)
private def s1 (u : R.BaseV) : ℕ := 2 ^ R.k1 u
private def rep1 (u : R.BaseV) : ℕ := 2 ^ (R.c0 + 1 - R.k1 u)

private lemma k1_le_c0 (u : R.BaseV) : R.k1 u ≤ R.c0 := by
  have hle : R.baseDeg1 u ≤ 2 ^ R.c0 := (R.baseDeg1_bounds u).2.trans R.two_B_in_le_pow_c0
  exact (Nat.clog_le_iff_le_pow (by omega)).mpr hle

private lemma s1_mul_rep1 (u : R.BaseV) : R.s1 u * R.rep1 u = R.B_0 := by
  have hk := R.k1_le_c0 u
  dsimp only [s1, rep1]; rw [← pow_add, R.B_0_eq]; congr 1; omega

private lemma rep1_bounds (u : R.BaseV) : 1 ≤ R.rep1 u ∧ R.rep1 u ≤ R.B_0 := by
  have hk := R.k1_le_c0 u
  dsimp only [rep1]; rw [R.B_0_eq]
  exact ⟨Nat.one_le_pow _ _ (by omega), Nat.pow_le_pow_right (by omega) (by omega)⟩

private lemma deg0_bounds (u : R.BaseV) :
    R.T_0 / 4 ≤ R.rep1 u * R.baseDeg1 u ∧ R.rep1 u * R.baseDeg1 u ≤ R.T_0 / 2 := by
  have hpos := (R.baseDeg1_bounds u).1
  have hk := R.k1_le_c0 u
  have hmul : R.rep1 u * R.s1 u = R.B_0 := by rw [mul_comm]; exact R.s1_mul_rep1 u
  have hle_s1 : R.baseDeg1 u ≤ R.s1 u := Nat.le_pow_clog (by omega) (R.baseDeg1 u)
  have hup : R.rep1 u * R.baseDeg1 u ≤ R.T_0 / 2 := by
    calc R.rep1 u * R.baseDeg1 u ≤ R.rep1 u * R.s1 u := Nat.mul_le_mul_left _ hle_s1
      _ = R.B_0 := hmul
      _ = R.T_0 / 2 := rfl
  have hlo : R.T_0 / 4 ≤ R.rep1 u * R.baseDeg1 u := by
    by_cases h1 : R.baseDeg1 u = 1
    · have hk0 : R.k1 u = 0 := by dsimp only [k1]; rw [h1]; decide
      have hrep : R.rep1 u = R.B_0 := by dsimp only [rep1]; rw [hk0, Nat.sub_zero, R.B_0_eq]
      rw [hrep, h1, mul_one, R.B_0_eq, R.T_0_div_four, pow_succ]; omega
    · have hkpos : 1 ≤ R.k1 u := Nat.clog_pos (by omega) (by omega)
      have hlt : 2 ^ (R.k1 u - 1) < R.baseDeg1 u :=
        (Nat.lt_clog_iff_pow_lt (by omega)).mp (by change R.k1 u - 1 < R.k1 u; omega)
      have hs1_eq : R.s1 u = 2 * 2 ^ (R.k1 u - 1) := by
        dsimp only [s1]
        conv_lhs => rw [show R.k1 u = (R.k1 u - 1) + 1 by omega]
        rw [pow_succ, mul_comm]
      have h2d : R.s1 u ≤ 2 * R.baseDeg1 u := by omega
      have h2m : R.B_0 ≤ 2 * (R.rep1 u * R.baseDeg1 u) := by
        calc R.B_0 = R.rep1 u * R.s1 u := hmul.symm
          _ ≤ R.rep1 u * (2 * R.baseDeg1 u) := Nat.mul_le_mul_left _ h2d
          _ = 2 * (R.rep1 u * R.baseDeg1 u) := by ring
      rw [R.B_0_eq, pow_succ] at h2m; rw [R.T_0_div_four]; omega
  exact ⟨hlo, hup⟩

private lemma k1_relay_leaf (v : Fin R.N.numVerts) (hv : 1 ≤ R.N.deg v) (p : Fin (R.N.deg v)) :
    R.k1 (R.mkRelay v hv (MidNode.leafOf (R.N.deg v) hv p)) = 1 := by
  dsimp only [k1]
  rw [R.baseDeg1_eq_relay ⟨v, hv⟩, MidNode.leafOf_w]; decide

private lemma k1_diff_le_two (e : R.BaseE) :
    R.k1 (R.src1 e) ≤ R.k1 (R.dst1 e) + 2 ∧ R.k1 (R.dst1 e) ≤ R.k1 (R.src1 e) + 2 := by
  rcases e with v | ⟨v, e⟩ | b | e | e
  · dsimp only [src1, dst1, k1]
    rw [R.baseDeg1_eq_relay v, MidNode.rootOf_w]
    dsimp only [baseDeg1, r0BaseDeg, baseKind1, mkOrig]
    have h1 := v.2
    have ⟨a, b⟩ := clog_diff_le_two_of_ratio (a := 2 * R.N.deg v.1) (b := R.N.deg v.1) (by omega) h1 (by omega) (by omega)
    exact ⟨b, a⟩
  · dsimp only [src1, dst1, k1]
    rw [R.baseDeg1_eq_relay v e.src, R.baseDeg1_eq_relay v e.dst]
    exact e.clog_diff_le_two
  · dsimp only [src1, dst1]; rw [R.k1_relay_leaf]
    have ha : R.k1 (R.mkAnc b.1 b.2) = 1 := by dsimp only [k1, baseDeg1, r0BaseDeg, baseKind1, mkAnc]; decide
    rw [ha]; omega
  · dsimp only [src1, dst1]; rw [R.k1_relay_leaf]
    have hc : R.k1 (R.mkCap e.1 e.2) = 0 := by dsimp only [k1, baseDeg1, r0BaseDeg, baseKind1, mkCap]; decide
    rw [hc]; omega
  · dsimp only [src1, dst1]; rw [R.k1_relay_leaf, R.k1_relay_leaf]; omega

/-- Classify the bottom edge incident to leaf port `(v, p)`. -/
private noncomputable def leafEdge (v : Fin R.N.numVerts) (p : Fin (R.N.deg v)) : R.BaseE × Bool :=
  match hw : R.N.wire v p with
  | Sum.inr b =>
      (R.mkExtE b ⟨⟨v, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩, true)
  | Sum.inl e =>
      if he1 : (R.intPorts e).card = 1 then
        (R.mkInt1E e he1, true)
      else
        have he2 : (R.intPorts e).card = 2 := by
          have hmem : (⟨v, p⟩ : R.Port) ∈ R.intPorts e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
          have hpos : 0 < (R.intPorts e).card := Finset.card_pos.mpr ⟨_, hmem⟩
          have hle := R.intPorts_card_le_two e
          omega
        if (⟨v, p⟩ : R.Port) = (R.int2Pair e he2).1 then
          (R.mkInt2E e he2, true)
        else
          (R.mkInt2E e he2, false)

private lemma leafEdge_congr {vp₁ vp₂ : R.Port} (h : vp₁ = vp₂) :
    R.leafEdge vp₁.1 vp₁.2 = R.leafEdge vp₂.1 vp₂.2 := by subst h; rfl

private lemma leafEdge_w1 (v : Fin R.N.numVerts) (p : Fin (R.N.deg v)) :
    R.w1 (R.leafEdge v p).1 = 1 := by
  unfold leafEdge
  split
  · rfl
  · rename_i e hw
    by_cases he1 : (R.intPorts e).card = 1
    · rw [dif_pos he1]; rfl
    · rw [dif_neg he1]
      dsimp only
      split_ifs <;> rfl

private lemma leafEdge_end (v : Fin R.N.numVerts) (hv : 1 ≤ R.N.deg v) (p : Fin (R.N.deg v)) :
    (if (R.leafEdge v p).2 = true then R.src1 (R.leafEdge v p).1 else R.dst1 (R.leafEdge v p).1) =
    R.mkRelay v hv (MidNode.leafOf (R.N.deg v) hv p) := by
  unfold leafEdge
  split
  · rename_i b hw
    dsimp only [↓reduceIte, src1, mkExtE]
    exact R.mkRelay_leaf_congr (R.extPort_unique b _ ⟨v, p⟩ hw).symm _ hv
  · rename_i e hw
    by_cases he1 : (R.intPorts e).card = 1
    · rw [dif_pos he1]; dsimp only [↓reduceIte, src1, mkInt1E]
      exact R.mkRelay_leaf_congr (R.int1Port_unique e he1 ⟨v, p⟩ hw).symm _ hv
    · rw [dif_neg he1]
      have he2 : (R.intPorts e).card = 2 := by
        have hmem : (⟨v, p⟩ : R.Port) ∈ R.intPorts e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
        have hpos : 0 < (R.intPorts e).card := Finset.card_pos.mpr ⟨_, hmem⟩
        have hle := R.intPorts_card_le_two e; omega
      by_cases h1 : (⟨v, p⟩ : R.Port) = (R.int2Pair e he2).1
      · rw [if_pos h1]; dsimp only [↓reduceIte, src1, mkInt2E]
        exact R.mkRelay_leaf_congr h1.symm _ hv
      · rw [if_neg h1]; dsimp only [Bool.false_eq_true, ↓reduceIte, dst1, mkInt2E]
        exact R.mkRelay_leaf_congr ((R.int2Pair_mem e he2 ⟨v, p⟩ hw).resolve_left h1).symm _ hv

private lemma leafEdge_of_extE (b : Fin R.nExt) (hb : R.extUsed b) :
    R.leafEdge (R.extPort b hb).1 (R.extPort b hb).2 = (R.mkExtE b hb, true) := by
  unfold leafEdge
  have hw := R.extPort_wire b hb
  split
  · rename_i b' hw'
    rw [hw] at hw'; injection hw' with hb'; subst hb'; rfl
  · rename_i e hw'; rw [hw] at hw'; cases hw'

private lemma leafEdge_of_int1E (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 1) :
    R.leafEdge (R.int1Port e he).1 (R.int1Port e he).2 = (R.mkInt1E e he, true) := by
  unfold leafEdge
  have hw := R.int1Port_wire e he
  split
  · rename_i b hw'; rw [hw] at hw'; cases hw'
  · rename_i e' hw'
    rw [hw] at hw'; injection hw' with he'; subst he'
    rw [dif_pos he]

private lemma leafEdge_of_int2E_fst (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 2) :
    R.leafEdge (R.int2Pair e he).1.1 (R.int2Pair e he).1.2 = (R.mkInt2E e he, true) := by
  unfold leafEdge
  have hw := R.int2Pair_wire1 e he
  split
  · rename_i b hw'; rw [hw] at hw'; cases hw'
  · rename_i e' hw'
    rw [hw] at hw'; injection hw' with he'; subst he'
    rw [dif_neg (by omega), if_pos rfl]

private lemma leafEdge_of_int2E_snd (e : Fin R.N.numIntEdges) (he : (R.intPorts e).card = 2) :
    R.leafEdge (R.int2Pair e he).2.1 (R.int2Pair e he).2.2 = (R.mkInt2E e he, false) := by
  unfold leafEdge
  have hw := R.int2Pair_wire2 e he
  split
  · rename_i b hw'; rw [hw] at hw'; cases hw'
  · rename_i e' hw'
    rw [hw] at hw'; injection hw' with he'; subst he'
    rw [dif_neg (by omega), if_neg (Ne.symm (R.int2Pair_ne e he))]

private abbrev Port1Target (u : R.BaseV) : Type :=
  Fin (R.extDeg1 u) ⊕
  (Σ' (e : R.BaseE) (_ : R.src1 e = u), Fin (R.w1 e)) ⊕
  (Σ' (e : R.BaseE) (_ : R.dst1 e = u), Fin (R.w1 e))

private noncomputable def port1To (u : R.BaseV) (q : Fin (R.baseDeg1 u)) : R.Port1Target u :=
  match u with
  | Sum.inl v =>
      Sum.inr (Sum.inl ⟨R.mkRootE v.1 v.2, rfl, q⟩)
  | Sum.inr (Sum.inr (Sum.inl b)) =>
      if hq : q.1 = 0 then Sum.inl ⟨0, Nat.zero_lt_one⟩
      else Sum.inr (Sum.inr ⟨R.mkExtE b.1 b.2, rfl, ⟨0, Nat.zero_lt_one⟩⟩)
  | Sum.inr (Sum.inr (Sum.inr e)) =>
      Sum.inr (Sum.inr ⟨R.mkInt1E e.1 e.2, rfl, ⟨0, Nat.zero_lt_one⟩⟩)
  | Sum.inr (Sum.inl ⟨v, n⟩) =>
      if h1 : q.1 < n.w then
        if hrt : n = MidNode.rootOf (R.N.deg v.1) then
          Sum.inr (Sum.inr ⟨R.mkRootE v.1 v.2, by dsimp only [dst1, mkRelay, mkRootE]; rw [hrt],
            ⟨q.1, Nat.lt_of_lt_of_eq h1 (by dsimp only [w1, mkRootE]; rw [hrt, MidNode.rootOf_w])⟩⟩)
        else
          let pe := n.parentEdge hrt
          Sum.inr (Sum.inr ⟨R.mkTreeE v.1 v.2 pe.1, by dsimp only [dst1, mkRelay, mkTreeE]; rw [pe.2],
            ⟨q.1, Nat.lt_of_lt_of_eq h1 (by dsimp only [w1, mkTreeE]; rw [← pe.1.dst_w_eq, pe.2])⟩⟩)
      else
        if hlf : n.isLeaf = true then
          let p : Fin (R.N.deg v.1) := ⟨n.leafPort hlf, n.leafPort_lt v.2 hlf⟩
          let le := R.leafEdge v.1 p
          have hlo : MidNode.leafOf (R.N.deg v.1) v.2 p = n := n.leafOf_leafPort v.2 hlf
          if hside : le.2 = true then
            Sum.inr (Sum.inl ⟨le.1, by
              have h := R.leafEdge_end v.1 v.2 p
              rw [if_pos hside, hlo] at h; exact h,
              ⟨0, by rw [R.leafEdge_w1]; exact Nat.zero_lt_one⟩⟩)
          else
            Sum.inr (Sum.inr ⟨le.1, by
              have h := R.leafEdge_end v.1 v.2 p
              rw [if_neg hside, hlo] at h; exact h,
              ⟨0, by rw [R.leafEdge_w1]; exact Nat.zero_lt_one⟩⟩)
        else
          let ce := n.childEdges (Bool.eq_false_iff.mpr hlf)
          if h2 : q.1 < n.w + n.wL then
            Sum.inr (Sum.inl ⟨R.mkTreeE v.1 v.2 ce.1.1, by dsimp only [src1, mkRelay, mkTreeE]; rw [ce.2.1],
              ⟨q.1 - n.w, by dsimp only [w1, mkTreeE]; rw [ce.2.2.2.1]; omega⟩⟩)
          else
            Sum.inr (Sum.inl ⟨R.mkTreeE v.1 v.2 ce.1.2, by dsimp only [src1, mkRelay, mkTreeE]; rw [ce.2.2.1],
              ⟨q.1 - n.w - n.wL, by
                have hqlt : q.1 < 2 * n.w := by
                  have h := q.2; dsimp only [baseDeg1, r0BaseDeg, baseKind1] at h
                  have := n.wL_add_wR; omega
                have := n.wL_add_wR
                dsimp only [w1, mkTreeE]; rw [ce.2.2.2.2.1]; omega⟩⟩)

private noncomputable def port1Inv (u : R.BaseV) (t : R.Port1Target u) : Fin (R.baseDeg1 u) :=
  match u, t with
  | Sum.inl _, Sum.inl p => Fin.elim0 p
  | Sum.inr (Sum.inl _), Sum.inl p => Fin.elim0 p
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => ⟨0, by dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega⟩
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl p => Fin.elim0 p
  | Sum.inl v, Sum.inr (Sum.inl ⟨e, he, j⟩) =>
      match e, he, j with
      | Sum.inl v', he, j =>
          ⟨j.1, by
            dsimp only [src1, mkOrig] at he; injection he with hv; subst hv; exact j.2⟩
      | Sum.inr (Sum.inl _), he, _ => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inl _)), he, _ => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), he, _ => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), he, _ => False.elim (by cases he)
  | Sum.inl _, Sum.inr (Sum.inr ⟨e, he, _⟩) =>
      match e, he with
      | Sum.inl _, he => False.elim (by cases he)
      | Sum.inr (Sum.inl _), he => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inl _)), he => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), he => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), he => False.elim (by cases he)
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inl ⟨e, he, _⟩) =>
      match e, he with
      | Sum.inl _, he => False.elim (by cases he)
      | Sum.inr (Sum.inl _), he => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inl _)), he => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), he => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), he => False.elim (by cases he)
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr ⟨_, _, _⟩) =>
      ⟨1, by dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega⟩
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inl ⟨e, he, _⟩) =>
      match e, he with
      | Sum.inl _, he => False.elim (by cases he)
      | Sum.inr (Sum.inl _), he => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inl _)), he => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), he => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), he => False.elim (by cases he)
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inr ⟨_, _, _⟩) =>
      ⟨0, by dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega⟩
  | Sum.inr (Sum.inl ⟨v, n⟩), Sum.inr (Sum.inl ⟨e, he, j⟩) =>
      match e, he, j with
      | Sum.inl _, he, _ => False.elim (by cases he)
      | Sum.inr (Sum.inl ⟨v', e'⟩), he, j =>
          have hvu : v' = v ∧ HEq e'.src n := R.relay_eq_unpack he
          have hnl : e'.src.isLeaf = false := e'.src_isLeaf_false
          let ce := e'.src.childEdges hnl
          if hc : e' = ce.1.1 then
            ⟨n.w + j.1, by
              rcases hvu with ⟨rfl, hn⟩; cases eq_of_heq hn
              have hw : j.1 < e'.src.wL := by rw [← ce.2.2.2.1, ← hc]; exact j.2
              have := e'.src.wL_add_wR
              dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega⟩
          else
            ⟨n.w + n.wL + j.1, by
              rcases hvu with ⟨rfl, hn⟩; cases eq_of_heq hn
              have h2 : e' = ce.1.2 := e'.eq_childEdges.resolve_left hc
              have hw : j.1 < e'.src.wR := by rw [← ce.2.2.2.2.1, ← h2]; exact j.2
              have := e'.src.wL_add_wR
              dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega⟩
      | Sum.inr (Sum.inr (Sum.inl _)), _, _ =>
          ⟨1, by
            have h := (n.w_bounds v.2).1; have := n.wL_add_wR
            dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega⟩
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), _, _ =>
          ⟨1, by
            have h := (n.w_bounds v.2).1; have := n.wL_add_wR
            dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega⟩
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), _, _ =>
          ⟨1, by
            have h := (n.w_bounds v.2).1; have := n.wL_add_wR
            dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega⟩
  | Sum.inr (Sum.inl ⟨v, n⟩), Sum.inr (Sum.inr ⟨e, he, j⟩) =>
      match e, he, j with
      | Sum.inl v', he, j =>
          ⟨j.1, by
            have hvu : v' = v ∧ HEq (MidNode.rootOf (R.N.deg v'.1)) n := R.relay_eq_unpack he
            rcases hvu with ⟨rfl, hn⟩; cases eq_of_heq hn
            have hw := MidNode.rootOf_w (R.N.deg v'.1)
            have hsum := (MidNode.rootOf (R.N.deg v'.1)).wL_add_wR
            have hj := j.2; dsimp only [w1] at hj
            dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega⟩
      | Sum.inr (Sum.inl ⟨v', e'⟩), he, j =>
          ⟨j.1, by
            have hvu : v' = v ∧ HEq e'.dst n := R.relay_eq_unpack he
            rcases hvu with ⟨rfl, hn⟩; cases eq_of_heq hn
            have hw := e'.dst_w_eq; have hsum := e'.dst.wL_add_wR
            have hj := j.2; dsimp only [w1] at hj
            dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega⟩
      | Sum.inr (Sum.inr (Sum.inl _)), he, _ => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), he, _ => False.elim (by cases he)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), _, _ =>
          ⟨1, by
            have h := (n.w_bounds v.2).1; have := n.wL_add_wR
            dsimp only [baseDeg1, r0BaseDeg, baseKind1]; omega⟩

private lemma port1_left_inv (u : R.BaseV) (q : Fin (R.baseDeg1 u)) :
    R.port1Inv u (R.port1To u q) = q := by
  rcases u with v | ⟨v, n⟩ | b | e
  · rfl
  · dsimp only [port1To]
    by_cases h1 : q.1 < n.w
    · rw [dif_pos h1]
      by_cases hrt : n = MidNode.rootOf (R.N.deg v.1)
      · rw [dif_pos hrt]; rfl
      · rw [dif_neg hrt]; rfl
    · rw [dif_neg h1]
      by_cases hlf : n.isLeaf = true
      · rw [dif_pos hlf]
        have hnw : n.w = 1 := by
          have := n.leafOf_leafPort v.2 hlf
          rw [← this, MidNode.leafOf_w]
        have hq1 : q.1 = 1 := by
          have hq := q.2; dsimp only [baseDeg1, r0BaseDeg, baseKind1] at hq
          have := n.wL_add_wR; omega
        set p : Fin (R.N.deg v.1) := ⟨n.leafPort hlf, n.leafPort_lt v.2 hlf⟩
        have hcase : (∃ b hb, R.leafEdge v.1 p = (R.mkExtE b hb, true)) ∨
            (∃ e he, R.leafEdge v.1 p = (R.mkInt1E e he, true)) ∨
            (∃ e he, R.leafEdge v.1 p = (R.mkInt2E e he, true)) ∨
            (∃ e he, R.leafEdge v.1 p = (R.mkInt2E e he, false)) := by
          unfold leafEdge
          split
          · rename_i b hw; exact Or.inl ⟨b, ⟨⟨v.1, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩, rfl⟩
          · rename_i e hw
            by_cases he1 : (R.intPorts e).card = 1
            · rw [dif_pos he1]; exact Or.inr (Or.inl ⟨e, he1, rfl⟩)
            · rw [dif_neg he1]
              have he2 : (R.intPorts e).card = 2 := by
                have hmem : (⟨v.1, p⟩ : R.Port) ∈ R.intPorts e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
                have hpos : 0 < (R.intPorts e).card := Finset.card_pos.mpr ⟨_, hmem⟩
                have hle := R.intPorts_card_le_two e; omega
              by_cases hfst : (⟨v.1, p⟩ : R.Port) = (R.int2Pair e he2).1
              · rw [if_pos hfst]; exact Or.inr (Or.inr (Or.inl ⟨e, he2, rfl⟩))
              · rw [if_neg hfst]; exact Or.inr (Or.inr (Or.inr ⟨e, he2, rfl⟩))
        have hInv : ∀ (el : R.BaseE) (sd : Bool), R.leafEdge v.1 p = (el, sd) →
            ((∃ b hb, el = R.mkExtE b hb ∧ sd = true) ∨
             (∃ e he, el = R.mkInt1E e he ∧ sd = true) ∨
             (∃ e he, el = R.mkInt2E e he ∧ sd = true) ∨
             (∃ e he, el = R.mkInt2E e he ∧ sd = false)) →
            R.port1Inv (Sum.inr (Sum.inl ⟨v, n⟩))
              (if hside : (R.leafEdge v.1 p).2 = true then
                Sum.inr (Sum.inl ⟨(R.leafEdge v.1 p).1, by
                  have h := R.leafEdge_end v.1 v.2 p
                  rw [if_pos hside, n.leafOf_leafPort v.2 hlf] at h; exact h,
                  ⟨0, by rw [R.leafEdge_w1]; exact Nat.zero_lt_one⟩⟩)
              else
                Sum.inr (Sum.inr ⟨(R.leafEdge v.1 p).1, by
                  have h := R.leafEdge_end v.1 v.2 p
                  rw [if_neg hside, n.leafOf_leafPort v.2 hlf] at h; exact h,
                  ⟨0, by rw [R.leafEdge_w1]; exact Nat.zero_lt_one⟩⟩)) = q := by
          intro el sd hle hdisj
          rcases hdisj with ⟨b, hb, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
          · rw [dif_pos (by rw [hle])]
            have h1' : (R.leafEdge v.1 p).1 = R.mkExtE b hb := by rw [hle]
            have : ∀ (e' : R.BaseE) (he' : R.src1 e' = Sum.inr (Sum.inl ⟨v, n⟩)) (j : Fin (R.w1 e')),
                e' = R.mkExtE b hb → R.port1Inv (Sum.inr (Sum.inl ⟨v, n⟩)) (Sum.inr (Sum.inl ⟨e', he', j⟩)) = q := by
              rintro _ _ _ rfl; exact Fin.ext (by dsimp only [port1Inv]; exact hq1.symm)
            exact this _ _ _ h1'
          · rw [dif_pos (by rw [hle])]
            have h1' : (R.leafEdge v.1 p).1 = R.mkInt1E e he := by rw [hle]
            have : ∀ (e' : R.BaseE) (he' : R.src1 e' = Sum.inr (Sum.inl ⟨v, n⟩)) (j : Fin (R.w1 e')),
                e' = R.mkInt1E e he → R.port1Inv (Sum.inr (Sum.inl ⟨v, n⟩)) (Sum.inr (Sum.inl ⟨e', he', j⟩)) = q := by
              rintro _ _ _ rfl; exact Fin.ext (by dsimp only [port1Inv]; exact hq1.symm)
            exact this _ _ _ h1'
          · rw [dif_pos (by rw [hle])]
            have h1' : (R.leafEdge v.1 p).1 = R.mkInt2E e he := by rw [hle]
            have : ∀ (e' : R.BaseE) (he' : R.src1 e' = Sum.inr (Sum.inl ⟨v, n⟩)) (j : Fin (R.w1 e')),
                e' = R.mkInt2E e he → R.port1Inv (Sum.inr (Sum.inl ⟨v, n⟩)) (Sum.inr (Sum.inl ⟨e', he', j⟩)) = q := by
              rintro _ _ _ rfl; exact Fin.ext (by dsimp only [port1Inv]; exact hq1.symm)
            exact this _ _ _ h1'
          · rw [dif_neg (by rw [hle]; exact Bool.false_ne_true)]
            have h1' : (R.leafEdge v.1 p).1 = R.mkInt2E e he := by rw [hle]
            have : ∀ (e' : R.BaseE) (he' : R.dst1 e' = Sum.inr (Sum.inl ⟨v, n⟩)) (j : Fin (R.w1 e')),
                e' = R.mkInt2E e he → R.port1Inv (Sum.inr (Sum.inl ⟨v, n⟩)) (Sum.inr (Sum.inr ⟨e', he', j⟩)) = q := by
              rintro _ _ _ rfl; exact Fin.ext (by dsimp only [port1Inv]; exact hq1.symm)
            exact this _ _ _ h1'
        rcases hcase with ⟨b, hb, hle⟩ | ⟨e, he, hle⟩ | ⟨e, he, hle⟩ | ⟨e, he, hle⟩
        · exact hInv _ _ hle (Or.inl ⟨b, hb, rfl, rfl⟩)
        · exact hInv _ _ hle (Or.inr (Or.inl ⟨e, he, rfl, rfl⟩))
        · exact hInv _ _ hle (Or.inr (Or.inr (Or.inl ⟨e, he, rfl, rfl⟩)))
        · exact hInv _ _ hle (Or.inr (Or.inr (Or.inr ⟨e, he, rfl, rfl⟩)))
      · rw [dif_neg hlf]
        set ce := n.childEdges (Bool.eq_false_iff.mpr hlf)
        have ⟨hsrc1, hsrc2⟩ := n.childEdges_src_eq (Bool.eq_false_iff.mpr hlf)
        by_cases h2 : q.1 < n.w + n.wL
        · rw [dif_pos h2]; dsimp only [port1Inv, mkTreeE]
          rw [dif_pos hsrc1.symm]; apply Fin.ext; dsimp only; omega
        · rw [dif_neg h2]; dsimp only [port1Inv, mkTreeE]
          have hne : ce.1.2 ≠ (ce.1.2.src.childEdges ce.1.2.src_isLeaf_false).1.1 := by
            rw [hsrc2]; exact ce.2.2.2.2.2.symm
          rw [dif_neg hne]; apply Fin.ext; dsimp only; omega
  · dsimp only [port1To]
    by_cases hq : q.1 = 0
    · rw [dif_pos hq]; apply Fin.ext; dsimp only [port1Inv]; omega
    · rw [dif_neg hq]; apply Fin.ext; dsimp only [port1Inv]
      have := q.2; dsimp only [baseDeg1, r0BaseDeg, baseKind1] at this; omega
  · apply Fin.ext; dsimp only [port1To, port1Inv]
    have := q.2; dsimp only [baseDeg1, r0BaseDeg, baseKind1] at this; omega

private lemma port1_right_inv (u : R.BaseV) (t : R.Port1Target u) :
    R.port1To u (R.port1Inv u t) = t := by
  rcases u with v | ⟨v, n⟩ | b | e
  · rcases t with p | ⟨e', he, j⟩ | ⟨e', he, j⟩
    · exact Fin.elim0 p
    · rcases e' with v' | ⟨v', e''⟩ | b' | e'' | e''
      · dsimp only [src1, mkOrig] at he; injection he with hv; subst hv; rfl
      · cases he
      · cases he
      · cases he
      · cases he
    · rcases e' with v' | ⟨v', e''⟩ | b' | e'' | e'' <;> cases he
  · rcases t with p | ⟨e', he, j⟩ | ⟨e', he, j⟩
    · exact Fin.elim0 p
    · rcases e' with v' | ⟨v', e''⟩ | b' | e'' | e''
      · cases he
      · have ⟨hv, hn⟩ := R.relay_eq_unpack he; subst hv; cases eq_of_heq hn
        have hnl : e''.src.isLeaf = false := e''.src_isLeaf_false
        dsimp only [port1Inv]
        set ce := e''.src.childEdges hnl
        by_cases hc : e'' = ce.1.1
        · rw [dif_pos hc]; dsimp only [port1To]
          rw [dif_neg (by omega), dif_neg (by rw [hnl]; decide)]
          have hlt : e''.src.w + j.1 < e''.src.w + e''.src.wL := by
            have hj := j.2; dsimp only [w1] at hj
            have hweq : e''.w = e''.src.wL := by
              have h1 := ce.2.2.2.1; rw [← hc] at h1; exact h1
            omega
          rw [dif_pos hlt]
          congr 1; congr 1
          apply psigma_fin_ext
          · change R.mkTreeE v'.1 v'.2 ce.1.1 = R.mkTreeE v'.1 v'.2 e''; rw [← hc]
          · change e''.src.w + j.1 - e''.src.w = j.1; omega
        · rw [dif_neg hc]; dsimp only [port1To]
          have h2 : e'' = ce.1.2 := e''.eq_childEdges.resolve_left hc
          rw [dif_neg (by omega), dif_neg (by rw [hnl]; decide), dif_neg (by omega)]
          congr 1; congr 1
          apply psigma_fin_ext
          · change R.mkTreeE v'.1 v'.2 ce.1.2 = R.mkTreeE v'.1 v'.2 e''; rw [← h2]
          · change e''.src.w + e''.src.wL + j.1 - e''.src.w - e''.src.wL = j.1; omega
      · have ⟨hlf, hnw, hport⟩ := R.leaf_mkRelay_of_eq (R.extPort b'.1 b'.2) v n _ he
        dsimp only [port1Inv, port1To]
        rw [dif_neg (by omega), dif_pos hlf]
        have hle : R.leafEdge v.1 ⟨n.leafPort hlf, n.leafPort_lt v.2 hlf⟩ = (R.mkExtE b'.1 b'.2, true) :=
          (R.leafEdge_congr hport).trans (R.leafEdge_of_extE b'.1 b'.2)
        rw [dif_pos (by rw [hle])]
        congr 1; congr 1
        apply psigma_fin_ext
        · dsimp only; rw [hle]; rfl
        · have := j.2; dsimp only [w1] at this; change 0 = j.1; omega
      · have ⟨hlf, hnw, hport⟩ := R.leaf_mkRelay_of_eq (R.int1Port e''.1 e''.2) v n _ he
        dsimp only [port1Inv, port1To]
        rw [dif_neg (by omega), dif_pos hlf]
        have hle : R.leafEdge v.1 ⟨n.leafPort hlf, n.leafPort_lt v.2 hlf⟩ = (R.mkInt1E e''.1 e''.2, true) :=
          (R.leafEdge_congr hport).trans (R.leafEdge_of_int1E e''.1 e''.2)
        rw [dif_pos (by rw [hle])]
        congr 1; congr 1
        apply psigma_fin_ext
        · dsimp only; rw [hle]; rfl
        · have := j.2; dsimp only [w1] at this; change 0 = j.1; omega
      · have ⟨hlf, hnw, hport⟩ := R.leaf_mkRelay_of_eq (R.int2Pair e''.1 e''.2).1 v n _ he
        dsimp only [port1Inv, port1To]
        rw [dif_neg (by omega), dif_pos hlf]
        have hle : R.leafEdge v.1 ⟨n.leafPort hlf, n.leafPort_lt v.2 hlf⟩ = (R.mkInt2E e''.1 e''.2, true) :=
          (R.leafEdge_congr hport).trans (R.leafEdge_of_int2E_fst e''.1 e''.2)
        rw [dif_pos (by rw [hle])]
        congr 1; congr 1
        apply psigma_fin_ext
        · dsimp only; rw [hle]; rfl
        · have := j.2; dsimp only [w1] at this; change 0 = j.1; omega
    · rcases e' with v' | ⟨v', e''⟩ | b' | e'' | e''
      · have ⟨hv, hn⟩ := R.relay_eq_unpack he; subst hv; cases eq_of_heq hn
        dsimp only [port1Inv, port1To]
        have hj : j.1 < (MidNode.rootOf (R.N.deg v'.1)).w := by
          rw [MidNode.rootOf_w]; exact j.2
        rw [dif_pos hj, dif_pos rfl]; rfl
      · have ⟨hv, hn⟩ := R.relay_eq_unpack he; subst hv; cases eq_of_heq hn
        dsimp only [port1Inv, port1To]
        have hj : j.1 < e''.dst.w := by rw [e''.dst_w_eq]; exact j.2
        rw [dif_pos hj, dif_neg e''.dst_ne_rootOf]
        congr 1; congr 1
        apply psigma_fin_ext
        · dsimp only [mkTreeE]; exact congrArg (fun x : MidEdge (R.N.deg v'.1) => (Sum.inr (Sum.inl ⟨v', x⟩) : R.BaseE)) e''.eq_parentEdge.symm
        · rfl
      · cases he
      · cases he
      · have ⟨hlf, hnw, hport⟩ := R.leaf_mkRelay_of_eq (R.int2Pair e''.1 e''.2).2 v n _ he
        dsimp only [port1Inv, port1To]
        rw [dif_neg (by omega), dif_pos hlf]
        have hle : R.leafEdge v.1 ⟨n.leafPort hlf, n.leafPort_lt v.2 hlf⟩ = (R.mkInt2E e''.1 e''.2, false) :=
          (R.leafEdge_congr hport).trans (R.leafEdge_of_int2E_snd e''.1 e''.2)
        rw [dif_neg (by rw [hle]; exact Bool.false_ne_true)]
        congr 1; congr 1
        apply psigma_fin_ext
        · dsimp only; rw [hle]; rfl
        · have := j.2; dsimp only [w1] at this; change 0 = j.1; omega
  · rcases t with p | ⟨e', he, j⟩ | ⟨e', he, j⟩
    · dsimp only [port1Inv, port1To]; rw [dif_pos rfl]
      congr 1; exact Fin.ext (Nat.lt_one_iff.mp p.2).symm
    · rcases e' with v' | ⟨v', e''⟩ | b' | e'' | e'' <;> cases he
    · rcases e' with v' | ⟨v', e''⟩ | b' | e'' | e''
      · cases he
      · cases he
      · dsimp only [dst1, mkAnc] at he; injection he with h1; injection h1 with h2; injection h2 with hb; subst hb
        dsimp only [port1Inv, port1To]; rw [dif_neg (by omega)]
        congr 1; congr 1
        apply psigma_fin_ext
        · rfl
        · exact (Nat.lt_one_iff.mp j.2).symm
      · cases he
      · cases he
  · rcases t with p | ⟨e', he, j⟩ | ⟨e', he, j⟩
    · exact Fin.elim0 p
    · rcases e' with v' | ⟨v', e''⟩ | b' | e'' | e'' <;> cases he
    · rcases e' with v' | ⟨v', e''⟩ | b' | e'' | e''
      · cases he
      · cases he
      · cases he
      · dsimp only [dst1, mkCap] at he; injection he with h1; injection h1 with h2; injection h2 with he'; subst he'
        dsimp only [port1Inv, port1To]
        congr 1; congr 1
        apply psigma_fin_ext
        · rfl
        · exact (Nat.lt_one_iff.mp j.2).symm
      · cases he

private noncomputable def port1Equiv (u : R.BaseV) : Fin (R.baseDeg1 u) ≃ R.Port1Target u :=
  ⟨R.port1To u, R.port1Inv u, R.port1_left_inv u, R.port1_right_inv u⟩

private noncomputable def eval1Read (x : Fin R.nExt → Bool)
    (assign : (e : R.BaseE) → Fin (R.w1 e) → Bool) (u : R.BaseV) : Fin (R.baseDeg1 u) → Bool :=
  fun q =>
    match R.port1Equiv u q with
    | Sum.inl _ =>
        match u with
        | Sum.inr (Sum.inr (Sum.inl b)) => x b.1
        | _ => false
    | Sum.inr (Sum.inl ⟨e, _, j⟩) => assign e j
    | Sum.inr (Sum.inr ⟨e, _, j⟩) => assign e j

/-- Exact 1-copy evaluation of `(BaseV, BaseE)`. -/
private lemma eval1_eq (x : Fin R.nExt → Bool) :
    R.s_0 *
      (∑ assign : (e : R.BaseE) → Fin (R.w1 e) → Bool,
        ∏ u : R.BaseV, r0BaseTab R.N (R.baseKind1 u) (R.eval1Read x assign u)) =
    R.N.eval x := by
  -- Split `assign` in exact collapse order: `(aI, (aE, (aR, aT)))`
  let eAss : ((e : R.BaseE) → Fin (R.w1 e) → Bool) ≃
      ((e : { e : Fin R.N.numIntEdges // 1 ≤ (R.intPorts e).card }) → Bool) ×
      (((b : { b : Fin R.nExt // R.extUsed b }) → Bool) ×
       (((v : R.PosV) → Fin (R.N.deg v.1) → Bool) ×
        ((v : R.PosV) → (e : MidEdge (R.N.deg v.1)) → Fin e.w → Bool))) :=
    { toFun := fun a =>
        (fun e =>
          if he1 : (R.intPorts e.1).card = 1 then
            a (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨e.1, he1⟩)))) ⟨0, Nat.zero_lt_one⟩
          else
            a (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨e.1, by
              have := R.intPorts_card_le_two e.1; have := e.2; omega⟩)))) ⟨0, Nat.zero_lt_one⟩,
         (fun b => a (Sum.inr (Sum.inr (Sum.inl b))) ⟨0, Nat.zero_lt_one⟩,
          (fun v => a (Sum.inl v), fun v e => a (Sum.inr (Sum.inl ⟨v, e⟩)))))
      invFun := fun p e =>
        match e with
        | Sum.inl v => p.2.2.1 v
        | Sum.inr (Sum.inl ⟨v, e'⟩) => p.2.2.2 v e'
        | Sum.inr (Sum.inr (Sum.inl b)) => fun _ => p.2.1 b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl e'))) => fun _ => p.1 ⟨e'.1, by omega⟩
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr e'))) => fun _ => p.1 ⟨e'.1, by omega⟩
      left_inv := fun a => by
        funext e j
        rcases e with v | ⟨v, e'⟩ | b | e' | e'
        · rfl
        · rfl
        · have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
          subst hj; rfl
        · have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
          subst hj; dsimp only; rw [dif_pos e'.2]
        · have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
          subst hj; dsimp only; rw [dif_neg (by have := e'.2; omega)]
      right_inv := fun ⟨aI, ⟨aE, ⟨aR, aT⟩⟩⟩ => by
        refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl rfl))
        funext ⟨e, he⟩; dsimp only
        by_cases he1 : (R.intPorts e).card = 1
        · rw [dif_pos he1]
        · rw [dif_neg he1] }
  let leafVal (aE : { b : Fin R.nExt // R.extUsed b } → Bool)
      (aI : { e : Fin R.N.numIntEdges // 1 ≤ (R.intPorts e).card } → Bool)
      (v : R.PosV) (p : Fin (R.N.deg v.1)) : Bool :=
    match hw : R.N.wire v.1 p with
    | Sum.inr b => aE ⟨b, ⟨⟨v.1, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩⟩
    | Sum.inl e => aI ⟨e, Finset.card_pos.mpr ⟨⟨v.1, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩⟩
  have leafVal_inr : ∀ aE aI (v : R.PosV) (p : Fin (R.N.deg v.1)) (b : Fin R.nExt)
      (hw : R.N.wire v.1 p = Sum.inr b),
      leafVal aE aI v p = aE ⟨b, ⟨⟨v.1, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩⟩ := by
    intro aE aI v p b hw; dsimp only [leafVal]; split
    · rename_i b' hw'; rw [hw] at hw'; injection hw' with hb; subst hb; rfl
    · rename_i e' hw'; rw [hw] at hw'; cases hw'
  have leafVal_inl : ∀ aE aI (v : R.PosV) (p : Fin (R.N.deg v.1)) (e : Fin R.N.numIntEdges)
      (hw : R.N.wire v.1 p = Sum.inl e),
      leafVal aE aI v p = aI ⟨e, Finset.card_pos.mpr ⟨⟨v.1, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩⟩ := by
    intro aE aI v p e hw; dsimp only [leafVal]; split
    · rename_i b' hw'; rw [hw] at hw'; cases hw'
    · rename_i e' hw'; rw [hw] at hw'; injection hw' with he; subst he; rfl
  rw [← Fintype.sum_equiv eAss.symm _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  have hprod : ∀ aI aE aR aT,
      (∏ u : R.BaseV, r0BaseTab R.N (R.baseKind1 u)
        (R.eval1Read x (eAss.symm (aI, (aE, (aR, aT)))) u)) =
      (∏ v : R.PosV, R.N.table v.1 (aR v)) *
      (∏ b : { b : Fin R.nExt // R.extUsed b }, if x b.1 = aE b then (1 : K) else 0) *
      (∏ v : R.PosV, ∏ n : MidNode (R.N.deg v.1),
        relaySplitTab K 0 n.wL n.wR (midNodeBits v.2 (aR v) (leafVal aE aI v) (aT v) n)) := by
    intro aI aE aR aT
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma]
    have hcap : (∏ _e : { e : Fin R.N.numIntEdges // (R.intPorts e).card = 1 },
        r0BaseTab R.N (R.baseKind1 (Sum.inr (Sum.inr (Sum.inr _e))))
          (R.eval1Read x (eAss.symm (aI, (aE, (aR, aT)))) (Sum.inr (Sum.inr (Sum.inr _e))))) = 1 :=
      Finset.prod_eq_one fun _ _ => rfl
    rw [hcap, mul_one]
    have hanc : (∏ b : { b : Fin R.nExt // R.extUsed b },
        r0BaseTab R.N (R.baseKind1 (Sum.inr (Sum.inr (Sum.inl b))))
          (R.eval1Read x (eAss.symm (aI, (aE, (aR, aT)))) (Sum.inr (Sum.inr (Sum.inl b))))) =
        ∏ b : { b : Fin R.nExt // R.extUsed b }, if x b.1 = aE b then (1 : K) else 0 := by
      refine Finset.prod_congr rfl fun b _ => ?_
      let y : Fin (2 * (1 + 0)) → Bool := R.eval1Read x (eAss.symm (aI, (aE, (aR, aT)))) (Sum.inr (Sum.inr (Sum.inl b)))
      change relaySplitTab K 0 1 0 y = _
      rw [relaySplitTab_zero_eq]
      congr 1; apply propext; constructor
      · rintro ⟨hL, _⟩; exact hL ⟨0, Nat.zero_lt_one⟩
      · intro h; refine ⟨fun j => ?_, fun j => Fin.elim0 j⟩
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hj; exact h
    rw [hanc]
    have hrel : ∀ (v : R.PosV) (n : MidNode (R.N.deg v.1)),
        r0BaseTab R.N (R.baseKind1 (Sum.inr (Sum.inl ⟨v, n⟩)))
          (R.eval1Read x (eAss.symm (aI, (aE, (aR, aT)))) (Sum.inr (Sum.inl ⟨v, n⟩))) =
        relaySplitTab K 0 n.wL n.wR (midNodeBits v.2 (aR v) (leafVal aE aI v) (aT v) n) := by
      intro v n
      change relaySplitTab K 0 n.wL n.wR _ = _
      congr 1; funext q
      dsimp only [eval1Read, port1Equiv, Equiv.coe_fn_mk, port1To, midNodeBits]
      by_cases h1 : q.1 < n.w
      · rw [dif_pos h1, dif_pos h1]
        by_cases hrt : n = MidNode.rootOf (R.N.deg v.1)
        · rw [dif_pos hrt, dif_pos hrt]; rfl
        · rw [dif_neg hrt, dif_neg hrt]; rfl
      · rw [dif_neg h1, dif_neg h1]
        by_cases hlf : n.isLeaf = true
        · rw [dif_pos hlf, dif_pos hlf]
          set p : Fin (R.N.deg v.1) := ⟨n.leafPort hlf, n.leafPort_lt v.2 hlf⟩
          have hcore : eAss.symm (aI, (aE, (aR, aT))) (R.leafEdge v.1 p).1
                ⟨0, by rw [R.leafEdge_w1]; exact Nat.zero_lt_one⟩ = leafVal aE aI v p := by
            rcases hw : R.N.wire v.1 p with e | b
            · rw [leafVal_inl aE aI v p e hw]
              by_cases he1 : (R.intPorts e).card = 1
              · have hle : (R.leafEdge v.1 p).1 = R.mkInt1E e he1 := by
                  unfold leafEdge; split
                  · rename_i b' hw'; rw [hw] at hw'; cases hw'
                  · rename_i e' hw'; rw [hw] at hw'; injection hw' with he'; subst he'; rw [dif_pos he1]
                exact dep_fun_congr (eAss.symm (aI, (aE, (aR, aT)))) hle (b₂ := ⟨0, Nat.zero_lt_one⟩) rfl
              · have he2 : (R.intPorts e).card = 2 := by
                  have hmem : (⟨v.1, p⟩ : R.Port) ∈ R.intPorts e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
                  have hpos : 0 < (R.intPorts e).card := Finset.card_pos.mpr ⟨_, hmem⟩
                  have hle := R.intPorts_card_le_two e; omega
                have hle : (R.leafEdge v.1 p).1 = R.mkInt2E e he2 := by
                  unfold leafEdge; split
                  · rename_i b' hw'; rw [hw] at hw'; cases hw'
                  · rename_i e' hw'; rw [hw] at hw'; injection hw' with he'; subst he'
                    rw [dif_neg he1]; dsimp only; split_ifs <;> rfl
                exact dep_fun_congr (eAss.symm (aI, (aE, (aR, aT)))) hle (b₂ := ⟨0, Nat.zero_lt_one⟩) rfl
            · rw [leafVal_inr aE aI v p b hw]
              have hle : (R.leafEdge v.1 p).1 = R.mkExtE b ⟨⟨v.1, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩ := by
                unfold leafEdge; split
                · rename_i b' hw'; rw [hw] at hw'; injection hw' with hb; subst hb; rfl
                · rename_i e' hw'; rw [hw] at hw'; cases hw'
              exact dep_fun_congr (eAss.symm (aI, (aE, (aR, aT)))) hle (b₂ := ⟨0, Nat.zero_lt_one⟩) rfl
          by_cases hside : (R.leafEdge v.1 p).2 = true
          · rw [dif_pos hside]; exact hcore
          · rw [dif_neg hside]; exact hcore
        · rw [dif_neg hlf, dif_neg hlf]
          by_cases h2 : q.1 < n.w + n.wL
          · rw [dif_pos h2, dif_pos h2]; rfl
          · rw [dif_neg h2, dif_neg h2]; rfl
    have horig : (∏ v : R.PosV,
        r0BaseTab R.N (R.baseKind1 (Sum.inl v))
          (R.eval1Read x (eAss.symm (aI, (aE, (aR, aT)))) (Sum.inl v))) =
        ∏ v : R.PosV, R.N.table v.1 (aR v) :=
      Finset.prod_congr rfl fun v _ => rfl
    rw [horig]
    have hrel_prod : (∏ v : R.PosV, ∏ n : MidNode (R.N.deg v.1),
        r0BaseTab R.N (R.baseKind1 (Sum.inr (Sum.inl ⟨v, n⟩)))
          (R.eval1Read x (eAss.symm (aI, (aE, (aR, aT)))) (Sum.inr (Sum.inl ⟨v, n⟩)))) =
        ∏ v : R.PosV, ∏ n : MidNode (R.N.deg v.1),
          relaySplitTab K 0 n.wL n.wR (midNodeBits v.2 (aR v) (leafVal aE aI v) (aT v) n) :=
      Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun n _ => hrel v n
    rw [hrel_prod]; ring
  simp_rw [hprod]
  -- Collapse `aT`, then `aR`, then `aE`
  have hcollapse : ∀ aI,
      (∑ aE : { b : Fin R.nExt // R.extUsed b } → Bool,
       ∑ aR : (v : R.PosV) → Fin (R.N.deg v.1) → Bool,
       ∑ aT : (v : R.PosV) → (e : MidEdge (R.N.deg v.1)) → Fin e.w → Bool,
        (∏ v : R.PosV, R.N.table v.1 (aR v)) *
        (∏ b : { b : Fin R.nExt // R.extUsed b }, if x b.1 = aE b then (1 : K) else 0) *
        (∏ v : R.PosV, ∏ n : MidNode (R.N.deg v.1),
          relaySplitTab K 0 n.wL n.wR (midNodeBits v.2 (aR v) (leafVal aE aI v) (aT v) n))) =
      ∏ v : R.PosV, R.N.table v.1 (leafVal (fun b => x b.1) aI v) := by
    intro aI
    have hT : ∀ aE aR,
        (∑ aT : (v : R.PosV) → (e : MidEdge (R.N.deg v.1)) → Fin e.w → Bool,
          (∏ v : R.PosV, R.N.table v.1 (aR v)) *
          (∏ b : { b : Fin R.nExt // R.extUsed b }, if x b.1 = aE b then (1 : K) else 0) *
          (∏ v : R.PosV, ∏ n : MidNode (R.N.deg v.1),
            relaySplitTab K 0 n.wL n.wR (midNodeBits v.2 (aR v) (leafVal aE aI v) (aT v) n))) =
        (∏ v : R.PosV, R.N.table v.1 (aR v)) *
        (∏ b : { b : Fin R.nExt // R.extUsed b }, if x b.1 = aE b then (1 : K) else 0) *
        (if aR = leafVal aE aI then 1 else 0) := by
      intro aE aR
      rw [← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun v aTv => ∏ n : MidNode (R.N.deg v.1),
        relaySplitTab K 0 n.wL n.wR (midNodeBits v.2 (aR v) (leafVal aE aI v) aTv n))]
      congr 1; simp_rw [midTree_eval]
      rw [Finset.prod_ite_zero, Finset.prod_const_one]
      congr 1; apply propext; constructor
      · intro h; funext v; exact h v (Finset.mem_univ v)
      · intro h v _; exact congrFun h v
    simp_rw [hT]
    have hR : ∀ aE,
        (∑ aR : (v : R.PosV) → Fin (R.N.deg v.1) → Bool,
          (∏ v : R.PosV, R.N.table v.1 (aR v)) *
          (∏ b : { b : Fin R.nExt // R.extUsed b }, if x b.1 = aE b then (1 : K) else 0) *
          (if aR = leafVal aE aI then 1 else 0)) =
        (∏ v : R.PosV, R.N.table v.1 (leafVal aE aI v)) *
        (∏ b : { b : Fin R.nExt // R.extUsed b }, if x b.1 = aE b then (1 : K) else 0) := by
      intro aE
      rw [Finset.sum_eq_single (leafVal aE aI)]
      · simp
      · intro aR _ hne; rw [if_neg hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hR]
    rw [Finset.sum_eq_single (fun b : { b : Fin R.nExt // R.extUsed b } => x b.1)]
    · simp
    · intro aE _ hne
      have hex : ∃ b : { b : Fin R.nExt // R.extUsed b }, x b.1 ≠ aE b := by
        by_contra hall; push Not at hall; exact hne (funext fun b => (hall b).symm)
      rcases hex with ⟨b₀, hb₀⟩
      have hzero : (∏ b : { b : Fin R.nExt // R.extUsed b }, if x b.1 = aE b then (1 : K) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b₀) (if_neg hb₀)
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse]
  -- Combine `s_0` (deg-0 vertices + 0-endpoint edges) with `∑ aI, ∏ v : PosV` to get `R.N.eval x`
  dsimp only [s_0, TensorNet.eval]
  let eInt : (Fin R.N.numIntEdges → Bool) ≃
      ({ e : Fin R.N.numIntEdges // 1 ≤ (R.intPorts e).card } → Bool) ×
      ({ e : Fin R.N.numIntEdges // (R.intPorts e).card = 0 } → Bool) :=
    { toFun := fun a => (fun e => a e.1, fun e => a e.1)
      invFun := fun p e =>
        if h : 1 ≤ (R.intPorts e).card then p.1 ⟨e, h⟩ else p.2 ⟨e, by omega⟩
      left_inv := fun a => by funext e; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨p1, p2⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨e, h⟩; dsimp only; rw [dif_pos h]
        · funext ⟨e, h⟩; dsimp only; rw [dif_neg (by omega)] }
  rw [← Fintype.sum_equiv eInt.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  -- Factor `∏ v : Fin R.N.numVerts` into `deg = 0` and `1 ≤ deg`
  have hsplitV : ∀ aI aZ,
      (∏ v : Fin R.N.numVerts,
        R.N.table v (fun p => Sum.elim (eInt.symm (aI, aZ)) x (R.N.wire v p))) =
      (∏ v : Fin R.N.numVerts,
        if h0 : R.N.deg v = 0 then R.N.table v (fun p => Fin.elim0 (p.cast h0)) else 1) *
      (∏ v : R.PosV, R.N.table v.1 (leafVal (fun b => x b.1) aI v)) := by
    intro aI aZ
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin R.N.numVerts => R.N.deg v = 0)]
    congr 1
    · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin R.N.numVerts => R.N.deg v = 0)]
      have h1 : (∏ v ∈ Finset.univ.filter (fun v : Fin R.N.numVerts => ¬R.N.deg v = 0),
          if h0 : R.N.deg v = 0 then R.N.table v (fun p => Fin.elim0 (p.cast h0)) else 1) = 1 :=
        Finset.prod_eq_one fun v hv => dif_neg (Finset.mem_filter.mp hv).2
      rw [h1, mul_one]
      refine Finset.prod_congr rfl fun v hv => ?_
      have h0 : R.N.deg v = 0 := (Finset.mem_filter.mp hv).2
      rw [dif_pos h0]; congr 1; funext p; exact absurd p.2 (by omega)
    · rw [← Finset.prod_coe_sort]
      refine Fintype.prod_equiv
        { toFun := fun v => ⟨v.1, by have := (Finset.mem_filter.mp v.2).2; omega⟩
          invFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := v.2; omega⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun v => ?_
      congr 1; funext p
      dsimp only [Equiv.coe_fn_mk]
      rcases hw : R.N.wire v.1 p with e | b
      · rw [leafVal_inl (fun b => x b.1) aI ⟨v.1, by have := (Finset.mem_filter.mp v.2).2; omega⟩ p e hw]
        dsimp only [Sum.elim, eInt, Equiv.coe_fn_symm_mk]
        have hpos : 1 ≤ (R.intPorts e).card :=
          Finset.card_pos.mpr ⟨⟨v.1, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
        rw [dif_pos hpos]
      · rw [leafVal_inr (fun b => x b.1) aI ⟨v.1, by have := (Finset.mem_filter.mp v.2).2; omega⟩ p b hw]; rfl
  simp_rw [hsplitV]
  have hsumZ : (∑ _aZ : { e : Fin R.N.numIntEdges // (R.intPorts e).card = 0 } → Bool, (1 : K)) =
      ∏ _e ∈ Finset.univ.filter (fun e : Fin R.N.numIntEdges => (R.intPorts e).card = 0), (2 : K) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    exact Fintype.card_subtype _
  have hfactor : ∀ aI,
      (∑ _aZ : { e : Fin R.N.numIntEdges // (R.intPorts e).card = 0 } → Bool,
        (∏ v : Fin R.N.numVerts,
          if h0 : R.N.deg v = 0 then R.N.table v (fun p => Fin.elim0 (p.cast h0)) else 1) *
        (∏ v : R.PosV, R.N.table v.1 (leafVal (fun b => x b.1) aI v))) =
      ((∏ v : Fin R.N.numVerts,
          if h0 : R.N.deg v = 0 then R.N.table v (fun p => Fin.elim0 (p.cast h0)) else 1) *
       (∏ _e ∈ Finset.univ.filter (fun e : Fin R.N.numIntEdges => (R.intPorts e).card = 0), (2 : K))) *
      (∏ v : R.PosV, R.N.table v.1 (leafVal (fun b => x b.1) aI v)) := by
    intro aI
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset ({ e : Fin R.N.numIntEdges // (R.intPorts e).card = 0 } → Bool)).card : K) =
        ∏ _e ∈ Finset.univ.filter (fun e : Fin R.N.numIntEdges => (R.intPorts e).card = 0), (2 : K) := by
      rw [← hsumZ, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]; ring
  simp_rw [hfactor]
  rw [← Finset.mul_sum]

/-! #### Dyadic interval stacking of `B_0` copies of `(BaseV, BaseE)` -/

private noncomputable def edgeK (e : R.BaseE) : ℕ := max (R.k1 (R.src1 e)) (R.k1 (R.dst1 e))
private noncomputable def edgeM (e : R.BaseE) : ℕ := 2 ^ R.edgeK e
private noncomputable def edgeChunk (e : R.BaseE) : ℕ := 2 ^ (R.c0 + 1 - R.edgeK e)
private noncomputable def srcRatio (e : R.BaseE) : ℕ := 2 ^ (R.edgeK e - R.k1 (R.src1 e))
private noncomputable def dstRatio (e : R.BaseE) : ℕ := 2 ^ (R.edgeK e - R.k1 (R.dst1 e))

private lemma edgeK_le_c0 (e : R.BaseE) : R.edgeK e ≤ R.c0 :=
  max_le (R.k1_le_c0 _) (R.k1_le_c0 _)

private lemma edgeM_mul_chunk (e : R.BaseE) : R.edgeM e * R.edgeChunk e = R.B_0 := by
  have hk := R.edgeK_le_c0 e
  dsimp only [edgeM, edgeChunk]; rw [← pow_add, R.B_0_eq]; congr 1; omega

private lemma srcRatio_le_four (e : R.BaseE) : R.srcRatio e ≤ 4 := by
  have ⟨_, h2⟩ := R.k1_diff_le_two e
  have hle : R.edgeK e - R.k1 (R.src1 e) ≤ 2 := by dsimp only [edgeK]; omega
  calc R.srcRatio e = 2 ^ (R.edgeK e - R.k1 (R.src1 e)) := rfl
    _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
    _ = 4 := by decide

private lemma dstRatio_le_four (e : R.BaseE) : R.dstRatio e ≤ 4 := by
  have ⟨h1, _⟩ := R.k1_diff_le_two e
  have hle : R.edgeK e - R.k1 (R.dst1 e) ≤ 2 := by dsimp only [edgeK]; omega
  calc R.dstRatio e = 2 ^ (R.edgeK e - R.k1 (R.dst1 e)) := rfl
    _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
    _ = 4 := by decide

private lemma s1_mul_srcRatio (e : R.BaseE) : R.s1 (R.src1 e) * R.srcRatio e = R.edgeM e := by
  have hle : R.k1 (R.src1 e) ≤ R.edgeK e := le_max_left _ _
  dsimp only [s1, srcRatio, edgeM]; rw [← pow_add]; congr 1; omega

private lemma s1_mul_dstRatio (e : R.BaseE) : R.s1 (R.dst1 e) * R.dstRatio e = R.edgeM e := by
  have hle : R.k1 (R.dst1 e) ≤ R.edgeK e := le_max_right _ _
  dsimp only [s1, dstRatio, edgeM]; rw [← pow_add]; congr 1; omega

private lemma srcRatio_mul_chunk (e : R.BaseE) : R.srcRatio e * R.edgeChunk e = R.rep1 (R.src1 e) := by
  have h1 : R.k1 (R.src1 e) ≤ R.edgeK e := le_max_left _ _
  have h2 : R.edgeK e ≤ R.c0 := R.edgeK_le_c0 e
  dsimp only [srcRatio, edgeChunk, rep1]; rw [← pow_add]; congr 1; omega

private lemma dstRatio_mul_chunk (e : R.BaseE) : R.dstRatio e * R.edgeChunk e = R.rep1 (R.dst1 e) := by
  have h1 : R.k1 (R.dst1 e) ≤ R.edgeK e := le_max_right _ _
  have h2 : R.edgeK e ≤ R.c0 := R.edgeK_le_c0 e
  dsimp only [dstRatio, edgeChunk, rep1]; rw [← pow_add]; congr 1; omega

private abbrev StackV : Type := Σ u : R.BaseV, Fin (R.s1 u)
private abbrev StackE : Type := Σ e : R.BaseE, Fin (R.edgeM e)

private noncomputable def srcStack (se : R.StackE) : R.StackV :=
  ⟨R.src1 se.1, ⟨se.2.1 / R.srcRatio se.1, by
    have hpos : 0 < R.srcRatio se.1 := Nat.two_pow_pos _
    rw [Nat.div_lt_iff_lt_mul hpos, R.s1_mul_srcRatio se.1]; exact se.2.2⟩⟩

private noncomputable def dstStack (se : R.StackE) : R.StackV :=
  ⟨R.dst1 se.1, ⟨se.2.1 / R.dstRatio se.1, by
    have hpos : 0 < R.dstRatio se.1 := Nat.two_pow_pos _
    rw [Nat.div_lt_iff_lt_mul hpos, R.s1_mul_dstRatio se.1]; exact se.2.2⟩⟩

private noncomputable def widthStack (se : R.StackE) : ℕ := R.edgeChunk se.1 * R.w1 se.1

private abbrev extDegStack (su : R.StackV) : ℕ := R.rep1 su.1 * R.extDeg1 su.1

private noncomputable def extWireStack (su : R.StackV) (p : Fin (R.extDegStack su)) :
    Fin (R.B_0 * R.nExt) :=
  match su with
  | ⟨Sum.inr (Sum.inr (Sum.inl b)), a⟩ =>
      finProdFinEquiv
        (⟨a.1 * R.rep1 (Sum.inr (Sum.inr (Sum.inl b))) + p.1, by
          have hp : p.1 < R.rep1 (Sum.inr (Sum.inr (Sum.inl b))) := by
            have := p.2; dsimp only [extDegStack, extDeg1] at this; omega
          have hmul := R.s1_mul_rep1 (Sum.inr (Sum.inr (Sum.inl b)))
          have ha := a.2
          have h1 : (a.1 + 1) * R.rep1 (Sum.inr (Sum.inr (Sum.inl b))) ≤ R.B_0 := by
            rw [← hmul]; exact Nat.mul_le_mul_right _ ha
          rw [Nat.add_mul, one_mul] at h1; omega⟩, b.1)
  | ⟨Sum.inl _, _⟩ => Fin.elim0 (p.cast (by simp [extDegStack, extDeg1]))
  | ⟨Sum.inr (Sum.inl _), _⟩ => Fin.elim0 (p.cast (by simp [extDegStack, extDeg1]))
  | ⟨Sum.inr (Sum.inr (Sum.inr _)), _⟩ => Fin.elim0 (p.cast (by simp [extDegStack, extDeg1]))

private lemma extWireStack_inj (su₁ : R.StackV) (p₁ : Fin (R.extDegStack su₁))
    (su₂ : R.StackV) (p₂ : Fin (R.extDegStack su₂))
    (h : R.extWireStack su₁ p₁ = R.extWireStack su₂ p₂) :
    (⟨su₁, p₁⟩ : Σ su : R.StackV, Fin (R.extDegStack su)) = ⟨su₂, p₂⟩ := by
  rcases su₁ with ⟨u₁, a₁⟩; rcases su₂ with ⟨u₂, a₂⟩
  rcases u₁ with v₁ | r₁ | b₁ | c₁
  · exact Fin.elim0 (p₁.cast (by simp [extDegStack, extDeg1]))
  · exact Fin.elim0 (p₁.cast (by simp [extDegStack, extDeg1]))
  · rcases u₂ with v₂ | r₂ | b₂ | c₂
    · exact Fin.elim0 (p₂.cast (by simp [extDegStack, extDeg1]))
    · exact Fin.elim0 (p₂.cast (by simp [extDegStack, extDeg1]))
    · dsimp only [extWireStack] at h
      have hpair := finProdFinEquiv.injective h
      rcases Prod.mk.inj hpair with ⟨hc, hb⟩
      have hb_sub : b₁ = b₂ := Subtype.ext hb
      subst hb_sub
      have hval := congrArg Fin.val hc; dsimp only at hval
      have hp1 : p₁.1 < R.rep1 (Sum.inr (Sum.inr (Sum.inl b₁))) := by
        have := p₁.2; dsimp only [extDegStack, extDeg1] at this; omega
      have hp2 : p₂.1 < R.rep1 (Sum.inr (Sum.inr (Sum.inl b₁))) := by
        have := p₂.2; dsimp only [extDegStack, extDeg1] at this; omega
      have hpos : 0 < R.rep1 (Sum.inr (Sum.inr (Sum.inl b₁))) := (R.rep1_bounds _).1
      have ha_eq : a₁.1 = a₂.1 := by
        have h1 := congrArg (· / R.rep1 (Sum.inr (Sum.inr (Sum.inl b₁)))) hval
        rw [mul_add_div_right hpos, mul_add_div_right hpos, Nat.div_eq_of_lt hp1, Nat.div_eq_of_lt hp2] at h1
        omega
      have ha : a₁ = a₂ := Fin.ext ha_eq
      subst ha
      have hp : p₁ = p₂ := Fin.ext (by omega)
      subst hp; rfl
    · exact Fin.elim0 (p₂.cast (by simp [extDegStack, extDeg1]))
  · exact Fin.elim0 (p₁.cast (by simp [extDegStack, extDeg1]))

private lemma srcStack_ne_dstStack (se : R.StackE) : R.srcStack se ≠ R.dstStack se := by
  intro h
  exact R.src1_ne_dst1 se.1 (congrArg Sigma.fst h)

/-- Explicit list of `≤ 3` incident `BaseE` edges for any `u : BaseV`. -/
private noncomputable def incBaseEdges (u : R.BaseV) : List R.BaseE :=
  match u with
  | Sum.inl v => [R.mkRootE v.1 v.2]
  | Sum.inr (Sum.inr (Sum.inl b)) => [R.mkExtE b.1 b.2]
  | Sum.inr (Sum.inr (Sum.inr e)) => [R.mkInt1E e.1 e.2]
  | Sum.inr (Sum.inl ⟨v, n⟩) =>
      let par : R.BaseE :=
        if hrt : n = MidNode.rootOf (R.N.deg v.1) then R.mkRootE v.1 v.2
        else R.mkTreeE v.1 v.2 (n.parentEdge hrt).1
      if hlf : n.isLeaf = true then
        [par, (R.leafEdge v.1 ⟨n.leafPort hlf, n.leafPort_lt v.2 hlf⟩).1]
      else
        let ce := n.childEdges (Bool.eq_false_iff.mpr hlf)
        [par, R.mkTreeE v.1 v.2 ce.1.1, R.mkTreeE v.1 v.2 ce.1.2]

private lemma incBaseEdges_length_le_three (u : R.BaseV) : (R.incBaseEdges u).length ≤ 3 := by
  rcases u with v | ⟨v, n⟩ | b | e
  · simp [incBaseEdges]
  · dsimp only [incBaseEdges]; split_ifs <;> simp
  · simp [incBaseEdges]
  · simp [incBaseEdges]

private lemma mem_incBaseEdges_of_inc (u : R.BaseV) (e : R.BaseE)
    (h : R.src1 e = u ∨ R.dst1 e = u) : e ∈ R.incBaseEdges u := by
  -- Every incident edge `(e, side)` corresponds to a port `q` via `port1Inv`!
  have h1 : ∃ j : Fin (R.w1 e), True := ⟨⟨0, R.w1_pos e⟩, trivial⟩
  rcases h1 with ⟨j, _⟩
  rcases h with he | he
  · rcases u with v | ⟨v, n⟩ | b | c
    · rcases e with v' | ⟨v', e'⟩ | b' | e' | e'
      · dsimp only [src1, mkOrig] at he; injection he with hv; subst hv; simp [incBaseEdges, mkRootE]
      · cases he
      · cases he
      · cases he
      · cases he
    · dsimp only [incBaseEdges]
      rcases e with v' | ⟨v', e'⟩ | b' | e' | e'
      · cases he
      · have ⟨hv, hn⟩ := R.relay_eq_unpack he; subst hv; cases eq_of_heq hn
        rw [dif_neg (by rw [e'.src_isLeaf_false]; decide)]
        rcases e'.eq_childEdges with h1 | h2
        · apply List.mem_cons_of_mem; dsimp only [mkTreeE]; rw [← h1]; exact List.mem_cons_self
        · apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; dsimp only [mkTreeE]; rw [← h2]; exact List.mem_cons_self
      · have ⟨hlf, _, hport⟩ := R.leaf_mkRelay_of_eq (R.extPort b'.1 b'.2) v n _ he
        rw [dif_pos hlf]; apply List.mem_cons_of_mem
        rw [(R.leafEdge_congr hport).trans (R.leafEdge_of_extE b'.1 b'.2)]; exact List.mem_cons_self
      · have ⟨hlf, _, hport⟩ := R.leaf_mkRelay_of_eq (R.int1Port e'.1 e'.2) v n _ he
        rw [dif_pos hlf]; apply List.mem_cons_of_mem
        rw [(R.leafEdge_congr hport).trans (R.leafEdge_of_int1E e'.1 e'.2)]; exact List.mem_cons_self
      · have ⟨hlf, _, hport⟩ := R.leaf_mkRelay_of_eq (R.int2Pair e'.1 e'.2).1 v n _ he
        rw [dif_pos hlf]; apply List.mem_cons_of_mem
        rw [(R.leafEdge_congr hport).trans (R.leafEdge_of_int2E_fst e'.1 e'.2)]; exact List.mem_cons_self
    · rcases e with v' | ⟨v', e'⟩ | b' | e' | e' <;> cases he
    · rcases e with v' | ⟨v', e'⟩ | b' | e' | e' <;> cases he
  · rcases u with v | ⟨v, n⟩ | b | c
    · rcases e with v' | ⟨v', e'⟩ | b' | e' | e' <;> cases he
    · dsimp only [incBaseEdges]
      rcases e with v' | ⟨v', e'⟩ | b' | e' | e'
      · have ⟨hv, hn⟩ := R.relay_eq_unpack he; subst hv; cases eq_of_heq hn
        by_cases hlf : (MidNode.rootOf (R.N.deg v'.1)).isLeaf = true
        · rw [dif_pos hlf, dif_pos rfl]; exact List.mem_cons_self
        · rw [dif_neg hlf, dif_pos rfl]; exact List.mem_cons_self
      · have ⟨hv, hn⟩ := R.relay_eq_unpack he; subst hv; cases eq_of_heq hn
        by_cases hlf : e'.dst.isLeaf = true
        · rw [dif_pos hlf, dif_neg e'.dst_ne_rootOf]; dsimp only [mkTreeE]; rw [← e'.eq_parentEdge]; exact List.mem_cons_self
        · rw [dif_neg hlf, dif_neg e'.dst_ne_rootOf]; dsimp only [mkTreeE]; rw [← e'.eq_parentEdge]; exact List.mem_cons_self
      · cases he
      · cases he
      · have ⟨hlf, _, hport⟩ := R.leaf_mkRelay_of_eq (R.int2Pair e'.1 e'.2).2 v n _ he
        rw [dif_pos hlf]; apply List.mem_cons_of_mem
        rw [(R.leafEdge_congr hport).trans (R.leafEdge_of_int2E_snd e'.1 e'.2)]; exact List.mem_cons_self
    · rcases e with v' | ⟨v', e'⟩ | b' | e' | e'
      · cases he
      · cases he
      · dsimp only [dst1, mkAnc] at he; injection he with h1; injection h1 with h2; injection h2 with hb; subst hb
        simp [incBaseEdges, mkExtE]
      · cases he
      · cases he
    · rcases e with v' | ⟨v', e'⟩ | b' | e' | e'
      · cases he
      · cases he
      · cases he
      · dsimp only [dst1, mkCap] at he; injection he with h1; injection h1 with h2; injection h2 with hc; subst hc
        simp [incBaseEdges, mkInt1E]
      · cases he

private noncomputable def adjStack (u v : R.StackV) : Bool :=
  decide (∃ se : R.StackE, (R.srcStack se = u ∧ R.dstStack se = v) ∨ (R.srcStack se = v ∧ R.dstStack se = u))

private lemma adjStack_symm (u v : R.StackV) : R.adjStack u v = R.adjStack v u := by
  dsimp only [adjStack]; congr 1; apply propext; constructor <;>
    (rintro ⟨se, h | h⟩; exact ⟨se, Or.inr h⟩; exact ⟨se, Or.inl h⟩)

private lemma adjStack_irrefl (u : R.StackV) : R.adjStack u u = false := by
  rw [adjStack, decide_eq_false_iff_not]
  rintro ⟨se, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact R.srcStack_ne_dstStack se (h1.trans h2.symm)
  · exact R.srcStack_ne_dstStack se (h1.trans h2.symm)

private lemma adjStack_deg_le_twelve (u : R.StackV) :
    (Finset.univ.filter fun v : R.StackV => R.adjStack u v = true).card ≤ 12 := by
  let nbrList : List R.StackV :=
    (R.incBaseEdges u.1).flatMap fun e =>
      (List.finRange 4).filterMap fun r =>
        if hsrc : R.src1 e = u.1 then
          if ht : u.2.1 * R.srcRatio e + r.1 < R.edgeM e then
            some (R.dstStack ⟨e, ⟨u.2.1 * R.srcRatio e + r.1, ht⟩⟩)
          else none
        else if hdst : R.dst1 e = u.1 then
          if ht : u.2.1 * R.dstRatio e + r.1 < R.edgeM e then
            some (R.srcStack ⟨e, ⟨u.2.1 * R.dstRatio e + r.1, ht⟩⟩)
          else none
        else none
  have hsub : (Finset.univ.filter fun v : R.StackV => R.adjStack u v = true) ⊆ nbrList.toFinset := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [adjStack, decide_eq_true_iff] at hv
    rcases hv.2 with ⟨⟨e, t⟩, ⟨hs, hd⟩ | ⟨hd, hs⟩⟩
    · have hsrc : R.src1 e = u.1 := congrArg Sigma.fst hs
      have hmem : e ∈ R.incBaseEdges u.1 := R.mem_incBaseEdges_of_inc u.1 e (Or.inl hsrc)
      have hdiv : t.1 / R.srcRatio e = u.2.1 := by
        rcases u with ⟨u1, a1⟩; dsimp only [srcStack] at hs
        have h2 := (Sigma.ext_iff.mp hs).2
        dsimp only at hsrc; subst hsrc
        exact congrArg Fin.val (eq_of_heq h2)
      have hrem_lt : t.1 % R.srcRatio e < 4 :=
        lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (R.srcRatio_le_four e)
      have ht_eq : u.2.1 * R.srcRatio e + t.1 % R.srcRatio e = t.1 := by
        rw [← hdiv, mul_comm]; exact Nat.div_add_mod t.1 (R.srcRatio e)
      rw [List.mem_toFinset, List.mem_flatMap]
      refine ⟨e, hmem, List.mem_filterMap.mpr ⟨⟨t.1 % R.srcRatio e, hrem_lt⟩, List.mem_finRange _, ?_⟩⟩
      rw [dif_pos hsrc, dif_pos (by rw [ht_eq]; exact t.2)]
      congr 1; rw [← hd]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext ht_eq))
    · have hdst : R.dst1 e = u.1 := congrArg Sigma.fst hs
      have hne : R.src1 e ≠ u.1 := fun h => R.src1_ne_dst1 e (h.trans hdst.symm)
      have hmem : e ∈ R.incBaseEdges u.1 := R.mem_incBaseEdges_of_inc u.1 e (Or.inr hdst)
      have hdiv : t.1 / R.dstRatio e = u.2.1 := by
        rcases u with ⟨u1, a1⟩; dsimp only [dstStack] at hs
        have h2 := (Sigma.ext_iff.mp hs).2
        dsimp only at hdst; subst hdst
        exact congrArg Fin.val (eq_of_heq h2)
      have hrem_lt : t.1 % R.dstRatio e < 4 :=
        lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (R.dstRatio_le_four e)
      have ht_eq : u.2.1 * R.dstRatio e + t.1 % R.dstRatio e = t.1 := by
        rw [← hdiv, mul_comm]; exact Nat.div_add_mod t.1 (R.dstRatio e)
      rw [List.mem_toFinset, List.mem_flatMap]
      refine ⟨e, hmem, List.mem_filterMap.mpr ⟨⟨t.1 % R.dstRatio e, hrem_lt⟩, List.mem_finRange _, ?_⟩⟩
      rw [dif_neg hne, dif_pos hdst, dif_pos (by rw [ht_eq]; exact t.2)]
      congr 1; rw [← hd]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext ht_eq))
  calc (Finset.univ.filter fun v : R.StackV => R.adjStack u v = true).card
      ≤ nbrList.toFinset.card := Finset.card_le_card hsub
    _ ≤ nbrList.length := List.toFinset_card_le _
    _ ≤ (R.incBaseEdges u.1).length * 4 := by
        dsimp only [nbrList]
        rw [List.length_flatMap]
        calc ((R.incBaseEdges u.1).map _).sum
            ≤ ((R.incBaseEdges u.1).map fun _ => 4).sum :=
              List.sum_le_sum fun e _ =>
                (List.length_filterMap_le _ _).trans (by simp)
          _ = (R.incBaseEdges u.1).length * 4 := by simp
    _ ≤ 3 * 4 := Nat.mul_le_mul_right 4 (R.incBaseEdges_length_le_three u.1)
    _ = 12 := rfl

private lemma incStackEdges_card_le_twelve (u : R.StackV) :
    (Finset.univ.filter fun se : R.StackE => R.srcStack se = u).card +
    (Finset.univ.filter fun se : R.StackE => R.dstStack se = u).card ≤ 12 := by
  let edgeList : List R.StackE :=
    (R.incBaseEdges u.1).flatMap fun e =>
      (List.finRange 4).filterMap fun r =>
        if hsrc : R.src1 e = u.1 then
          if ht : u.2.1 * R.srcRatio e + r.1 < R.edgeM e then
            some ⟨e, ⟨u.2.1 * R.srcRatio e + r.1, ht⟩⟩
          else none
        else if hdst : R.dst1 e = u.1 then
          if ht : u.2.1 * R.dstRatio e + r.1 < R.edgeM e then
            some ⟨e, ⟨u.2.1 * R.dstRatio e + r.1, ht⟩⟩
          else none
        else none
  have hdisj : Disjoint
      (Finset.univ.filter fun se : R.StackE => R.srcStack se = u)
      (Finset.univ.filter fun se : R.StackE => R.dstStack se = u) := by
    rw [Finset.disjoint_left]; intro se h1 h2
    exact R.srcStack_ne_dstStack se ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  have hsub : (Finset.univ.filter fun se : R.StackE => R.srcStack se = u) ∪
      (Finset.univ.filter fun se : R.StackE => R.dstStack se = u) ⊆ edgeList.toFinset := by
    intro ⟨e, t⟩ hmem
    rcases Finset.mem_union.mp hmem with hs | hd
    · have hs' : R.srcStack ⟨e, t⟩ = u := (Finset.mem_filter.mp hs).2
      have hsrc : R.src1 e = u.1 := congrArg Sigma.fst hs'
      have hme : e ∈ R.incBaseEdges u.1 := R.mem_incBaseEdges_of_inc u.1 e (Or.inl hsrc)
      have hdiv : t.1 / R.srcRatio e = u.2.1 := by
        rcases u with ⟨u1, a1⟩; dsimp only [srcStack] at hs'
        have h2 := (Sigma.ext_iff.mp hs').2; dsimp only at hsrc; subst hsrc
        exact congrArg Fin.val (eq_of_heq h2)
      have hrem_lt : t.1 % R.srcRatio e < 4 :=
        lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (R.srcRatio_le_four e)
      have ht_eq : u.2.1 * R.srcRatio e + t.1 % R.srcRatio e = t.1 := by
        rw [← hdiv, mul_comm]; exact Nat.div_add_mod t.1 (R.srcRatio e)
      rw [List.mem_toFinset, List.mem_flatMap]
      refine ⟨e, hme, List.mem_filterMap.mpr ⟨⟨t.1 % R.srcRatio e, hrem_lt⟩, List.mem_finRange _, ?_⟩⟩
      rw [dif_pos hsrc, dif_pos (by rw [ht_eq]; exact t.2)]
      congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext ht_eq))
    · have hd' : R.dstStack ⟨e, t⟩ = u := (Finset.mem_filter.mp hd).2
      have hdst : R.dst1 e = u.1 := congrArg Sigma.fst hd'
      have hne : R.src1 e ≠ u.1 := fun h => R.src1_ne_dst1 e (h.trans hdst.symm)
      have hme : e ∈ R.incBaseEdges u.1 := R.mem_incBaseEdges_of_inc u.1 e (Or.inr hdst)
      have hdiv : t.1 / R.dstRatio e = u.2.1 := by
        rcases u with ⟨u1, a1⟩; dsimp only [dstStack] at hd'
        have h2 := (Sigma.ext_iff.mp hd').2; dsimp only at hdst; subst hdst
        exact congrArg Fin.val (eq_of_heq h2)
      have hrem_lt : t.1 % R.dstRatio e < 4 :=
        lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (R.dstRatio_le_four e)
      have ht_eq : u.2.1 * R.dstRatio e + t.1 % R.dstRatio e = t.1 := by
        rw [← hdiv, mul_comm]; exact Nat.div_add_mod t.1 (R.dstRatio e)
      rw [List.mem_toFinset, List.mem_flatMap]
      refine ⟨e, hme, List.mem_filterMap.mpr ⟨⟨t.1 % R.dstRatio e, hrem_lt⟩, List.mem_finRange _, ?_⟩⟩
      rw [dif_neg hne, dif_pos hdst, dif_pos (by rw [ht_eq]; exact t.2)]
      congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext ht_eq))
  rw [← Finset.card_union_of_disjoint hdisj]
  calc ((Finset.univ.filter fun se : R.StackE => R.srcStack se = u) ∪
        (Finset.univ.filter fun se : R.StackE => R.dstStack se = u)).card
      ≤ edgeList.toFinset.card := Finset.card_le_card hsub
    _ ≤ edgeList.length := List.toFinset_card_le _
    _ ≤ (R.incBaseEdges u.1).length * 4 := by
        dsimp only [edgeList]
        rw [List.length_flatMap]
        calc ((R.incBaseEdges u.1).map _).sum
            ≤ ((R.incBaseEdges u.1).map fun _ => 4).sum :=
              List.sum_le_sum fun e _ =>
                (List.length_filterMap_le _ _).trans (by simp)
          _ = (R.incBaseEdges u.1).length * 4 := by simp
    _ ≤ 3 * 4 := Nat.mul_le_mul_right 4 (R.incBaseEdges_length_le_three u.1)
    _ = 12 := rfl

private lemma sum_N_deg_le : (∑ v : Fin R.N.numVerts, R.N.deg v) ≤ 2 * R.m := by
  have hcard : (∑ v : Fin R.N.numVerts, R.N.deg v) = Fintype.card R.Port := by
    rw [Fintype.card_sigma]; simp
  rw [hcard]
  have hpart : (Finset.univ : Finset R.Port).card =
      (∑ e : Fin R.N.numIntEdges, (R.intPorts e).card) +
      (∑ b : Fin R.nExt, (R.extPorts b).card) := by
    have hdisj : Finset.univ =
        (Finset.univ.biUnion R.intPorts) ∪ (Finset.univ.biUnion R.extPorts) := by
      ext vp; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
      cases hw : R.N.wire vp.1 vp.2 with
      | inl e => left; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
      | inr b => right; exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    have hdj : Disjoint (Finset.univ.biUnion R.intPorts) (Finset.univ.biUnion R.extPorts) := by
      rw [Finset.disjoint_left]; intro vp h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨e, _, he⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨b, _, hb⟩
      have h1' := (Finset.mem_filter.mp he).2
      have h2' := (Finset.mem_filter.mp hb).2
      rw [h1'] at h2'; cases h2'
    have hdjI : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin R.N.numIntEdges))) R.intPorts := by
      intro e1 _ e2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro vp h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; injection h2' with he; exact hne he
    have hdjE : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin R.nExt))) R.extPorts := by
      intro b1 _ b2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro vp h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; injection h2' with hb; exact hne hb
    rw [hdisj, Finset.card_union_of_disjoint hdj, Finset.card_biUnion hdjI, Finset.card_biUnion hdjE]
  rw [← Finset.card_univ, hpart]
  have hI : (∑ e : Fin R.N.numIntEdges, (R.intPorts e).card) ≤ 2 * R.N.numIntEdges := by
    calc (∑ e : Fin R.N.numIntEdges, (R.intPorts e).card)
        ≤ ∑ _e : Fin R.N.numIntEdges, 2 := Finset.sum_le_sum fun e _ => R.N.int_deg_le_two e
      _ = 2 * R.N.numIntEdges := by simp [mul_comm]
  have hE : (∑ b : Fin R.nExt, (R.extPorts b).card) ≤ R.nExt := by
    calc (∑ b : Fin R.nExt, (R.extPorts b).card)
        ≤ ∑ _b : Fin R.nExt, 1 := Finset.sum_le_sum fun b _ => R.N.ext_deg_le_one b
      _ = R.nExt := by simp
  have hsize : R.N.numVerts + R.N.numIntEdges + R.nExt ≤ R.m := R.hsize
  omega

private lemma card_StackV_le :
    Fintype.card R.StackV ≤ 32 * R.m * (Nat.log 2 (R.B_in + 1) + 3) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hsumD := R.sum_N_deg_le
  have h1 : (∑ v : R.PosV, R.s1 (Sum.inl v)) ≤ 2 * ∑ v : Fin R.N.numVerts, R.N.deg v := by
    calc (∑ v : R.PosV, R.s1 (Sum.inl v))
        ≤ ∑ v : R.PosV, 2 * R.N.deg v.1 :=
          Finset.sum_le_sum fun v _ => two_pow_clog_le_two_mul (R.N.deg v.1) v.2
      _ = 2 * ∑ v : R.PosV, R.N.deg v.1 := by rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ v : Fin R.N.numVerts, R.N.deg v := by
          apply Nat.mul_le_mul_left
          rw [← Finset.sum_subtype (Finset.univ.filter fun v : Fin R.N.numVerts => 1 ≤ R.N.deg v)
            (fun _ => by simp)]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hclog_le : ∀ v : R.PosV, Nat.clog 2 (R.N.deg v.1) + 1 ≤ Nat.log 2 (R.B_in + 1) + 2 := by
    intro v
    have hlt : R.B_in + 1 < 2 ^ (Nat.log 2 (R.B_in + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (R.B_in + 1)
    have hdv : R.N.deg v.1 ≤ 2 ^ (Nat.log 2 (R.B_in + 1) + 1) := (R.hdeg v.1).trans (by omega)
    have hc : Nat.clog 2 (R.N.deg v.1) ≤ Nat.log 2 (R.B_in + 1) + 1 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr hdv
    omega
  have h2 : (∑ v : R.PosV, ∑ n : MidNode (R.N.deg v.1), R.s1 (Sum.inr (Sum.inl ⟨v, n⟩))) ≤
      4 * (∑ v : Fin R.N.numVerts, R.N.deg v) * (Nat.log 2 (R.B_in + 1) + 2) := by
    calc (∑ v : R.PosV, ∑ n : MidNode (R.N.deg v.1), R.s1 (Sum.inr (Sum.inl ⟨v, n⟩)))
        = ∑ v : R.PosV, ∑ n : MidNode (R.N.deg v.1), 2 ^ Nat.clog 2 (2 * n.w) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun n _ => ?_
          dsimp only [s1, k1]; rw [show R.baseDeg1 (Sum.inr (Sum.inl ⟨v, n⟩)) = 2 * n.w from R.baseDeg1_eq_relay v n]
      _ ≤ ∑ v : R.PosV, 4 * R.N.deg v.1 * (Nat.clog 2 (R.N.deg v.1) + 1) :=
          Finset.sum_le_sum fun v _ => MidNode.sum_stack_le (R.N.deg v.1) v.2
      _ ≤ ∑ v : R.PosV, 4 * R.N.deg v.1 * (Nat.log 2 (R.B_in + 1) + 2) :=
          Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (hclog_le v)
      _ = 4 * (∑ v : R.PosV, R.N.deg v.1) * (Nat.log 2 (R.B_in + 1) + 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 4 * (∑ v : Fin R.N.numVerts, R.N.deg v) * (Nat.log 2 (R.B_in + 1) + 2) := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left
          rw [← Finset.sum_subtype (Finset.univ.filter fun v : Fin R.N.numVerts => 1 ≤ R.N.deg v)
            (fun _ => by simp)]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 : (∑ b : { b : Fin R.nExt // R.extUsed b }, R.s1 (Sum.inr (Sum.inr (Sum.inl b)))) ≤ 2 * R.nExt := by
    have hval : ∀ b : { b : Fin R.nExt // R.extUsed b }, R.s1 (Sum.inr (Sum.inr (Sum.inl b))) = 2 := by
      intro b; dsimp only [s1, k1, baseDeg1, r0BaseDeg, baseKind1]; decide
    simp_rw [hval, Finset.sum_const, smul_eq_mul, Finset.card_univ]
    have hle : Fintype.card { b : Fin R.nExt // R.extUsed b } ≤ R.nExt := by
      calc Fintype.card { b : Fin R.nExt // R.extUsed b }
          ≤ Fintype.card (Fin R.nExt) := Fintype.card_subtype_le _
        _ = R.nExt := Fintype.card_fin _
    omega
  have h4 : (∑ e : { e : Fin R.N.numIntEdges // (R.intPorts e).card = 1 },
      R.s1 (Sum.inr (Sum.inr (Sum.inr e)))) ≤ R.N.numIntEdges := by
    have hval : ∀ e : { e : Fin R.N.numIntEdges // (R.intPorts e).card = 1 },
        R.s1 (Sum.inr (Sum.inr (Sum.inr e))) = 1 := by
      intro e; dsimp only [s1, k1, baseDeg1, r0BaseDeg, baseKind1]; decide
    simp_rw [hval, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
    exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
  have hsize : R.N.numVerts + R.N.numIntEdges + R.nExt ≤ R.m := R.hsize
  have h2' : 4 * (∑ v : Fin R.N.numVerts, R.N.deg v) * (Nat.log 2 (R.B_in + 1) + 2) ≤
      8 * R.m * (Nat.log 2 (R.B_in + 1) + 2) := by
    apply Nat.mul_le_mul_right; omega
  have hfinal : 4 * R.m + 8 * R.m * (Nat.log 2 (R.B_in + 1) + 2) + 2 * R.m ≤
      32 * R.m * (Nat.log 2 (R.B_in + 1) + 3) := by
    set L := Nat.log 2 (R.B_in + 1)
    calc 4 * R.m + 8 * R.m * (L + 2) + 2 * R.m
        = 8 * R.m * L + 22 * R.m := by ring
      _ ≤ 32 * R.m * L + 96 * R.m := by
          have : 8 * R.m * L ≤ 32 * R.m * L := Nat.mul_le_mul_right L (by omega)
          omega
      _ = 32 * R.m * (L + 3) := by ring
  omega

private lemma card_anc_StackV_le :
    (Finset.univ.filter fun su : R.StackV => R.isAnc1 su.1 = true).card ≤ 2 * R.nExt := by
  let f : (Σ b : { b : Fin R.nExt // R.extUsed b }, Fin (R.s1 (Sum.inr (Sum.inr (Sum.inl b))))) → R.StackV :=
    fun p => ⟨Sum.inr (Sum.inr (Sum.inl p.1)), p.2⟩
  have hsub : (Finset.univ.filter fun su : R.StackV => R.isAnc1 su.1 = true) ⊆ Finset.univ.image f := by
    intro ⟨u, a⟩ hu
    rw [Finset.mem_filter] at hu
    rcases u with v | r | b | c
    · simp [isAnc1] at hu
    · simp [isAnc1] at hu
    · exact Finset.mem_image.mpr ⟨⟨b, a⟩, Finset.mem_univ _, rfl⟩
    · simp [isAnc1] at hu
  calc (Finset.univ.filter fun su : R.StackV => R.isAnc1 su.1 = true).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (Σ b : { b : Fin R.nExt // R.extUsed b }, Fin (R.s1 (Sum.inr (Sum.inr (Sum.inl b))))) :=
        Finset.card_image_le
    _ = ∑ b : { b : Fin R.nExt // R.extUsed b }, R.s1 (Sum.inr (Sum.inr (Sum.inl b))) := by
        rw [Fintype.card_sigma]; simp
    _ ≤ 2 * R.nExt := by
        have hval : ∀ b : { b : Fin R.nExt // R.extUsed b }, R.s1 (Sum.inr (Sum.inr (Sum.inl b))) = 2 := by
          intro b; dsimp only [s1, k1, baseDeg1, r0BaseDeg, baseKind1]; decide
        simp_rw [hval, Finset.sum_const, smul_eq_mul, Finset.card_univ]
        have hle : Fintype.card { b : Fin R.nExt // R.extUsed b } ≤ R.nExt :=
          (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
        omega

/-- Source-side stacking bijection at `(u, a)`. -/
private noncomputable def srcSideEquiv (su : R.StackV) :
    Fin (R.rep1 su.1) × (Σ' (e : R.BaseE) (_ : R.src1 e = su.1), Fin (R.w1 e)) ≃
    Σ' (se : R.StackE) (_ : R.srcStack se = su), Fin (R.widthStack se) :=
  { toFun := fun ⟨r, ⟨e, he, j⟩⟩ =>
      have hr : r.1 < R.srcRatio e * R.edgeChunk e := by rw [R.srcRatio_mul_chunk e, he]; exact r.2
      have hcp : 0 < R.edgeChunk e := Nat.two_pow_pos _
      have hqp : r.1 / R.edgeChunk e < R.srcRatio e := (Nat.div_lt_iff_lt_mul hcp).mpr hr
      have ht : su.2.1 * R.srcRatio e + r.1 / R.edgeChunk e < R.edgeM e := by
        have ha : su.2.1 < R.s1 (R.src1 e) := by rw [he]; exact su.2.2
        have hmul := R.s1_mul_srcRatio e
        have h1 : (su.2.1 + 1) * R.srcRatio e ≤ R.edgeM e := by
          rw [← hmul]; exact Nat.mul_le_mul_right _ ha
        rw [Nat.add_mul, one_mul] at h1; omega
      have hst : R.srcStack ⟨e, ⟨su.2.1 * R.srcRatio e + r.1 / R.edgeChunk e, ht⟩⟩ = su := by
        rcases su with ⟨u, a⟩; dsimp only [srcStack] at he ⊢
        refine Sigma.ext he ?_
        have hsr : 0 < R.srcRatio e := Nat.two_pow_pos _
        have hdiv : (a.1 * R.srcRatio e + r.1 / R.edgeChunk e) / R.srcRatio e = a.1 := by
          rw [mul_add_div_right hsr, Nat.div_eq_of_lt hqp, add_zero]
        cases he; exact heq_of_eq (Fin.ext hdiv)
      have hb : (r.1 % R.edgeChunk e) * R.w1 e + j.1 < R.widthStack ⟨e, ⟨su.2.1 * R.srcRatio e + r.1 / R.edgeChunk e, ht⟩⟩ := by
        dsimp only [widthStack]
        have hmod : r.1 % R.edgeChunk e < R.edgeChunk e := Nat.mod_lt _ hcp
        have h1 : (r.1 % R.edgeChunk e + 1) * R.w1 e ≤ R.edgeChunk e * R.w1 e :=
          Nat.mul_le_mul_right _ hmod
        rw [Nat.add_mul, one_mul] at h1; have := j.2; omega
      ⟨⟨e, ⟨su.2.1 * R.srcRatio e + r.1 / R.edgeChunk e, ht⟩⟩, hst,
        ⟨(r.1 % R.edgeChunk e) * R.w1 e + j.1, hb⟩⟩
    invFun := fun ⟨⟨e, t⟩, hst, bit⟩ =>
      have he : R.src1 e = su.1 := congrArg Sigma.fst hst
      have hwp : 0 < R.w1 e := R.w1_pos e
      have hcr : bit.1 / R.w1 e < R.edgeChunk e := by
        rw [Nat.div_lt_iff_lt_mul hwp]; exact bit.2
      have hqr : t.1 % R.srcRatio e < R.srcRatio e := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hr : (t.1 % R.srcRatio e) * R.edgeChunk e + bit.1 / R.w1 e < R.rep1 su.1 := by
        rw [← he, ← R.srcRatio_mul_chunk e]
        have h1 : (t.1 % R.srcRatio e + 1) * R.edgeChunk e ≤ R.srcRatio e * R.edgeChunk e :=
          Nat.mul_le_mul_right _ hqr
        rw [Nat.add_mul, one_mul] at h1; omega
      (⟨(t.1 % R.srcRatio e) * R.edgeChunk e + bit.1 / R.w1 e, hr⟩,
       ⟨e, he, ⟨bit.1 % R.w1 e, Nat.mod_lt _ hwp⟩⟩)
    left_inv := fun ⟨r, ⟨e, he, j⟩⟩ => by
      dsimp only
      have hsr : 0 < R.srcRatio e := Nat.two_pow_pos _
      have hcp : 0 < R.edgeChunk e := Nat.two_pow_pos _
      have hwp : 0 < R.w1 e := R.w1_pos e
      have hr : r.1 < R.srcRatio e * R.edgeChunk e := by rw [R.srcRatio_mul_chunk e, he]; exact r.2
      have hqp : r.1 / R.edgeChunk e < R.srcRatio e := (Nat.div_lt_iff_lt_mul hcp).mpr hr
      have hmod1 : (su.2.1 * R.srcRatio e + r.1 / R.edgeChunk e) % R.srcRatio e = r.1 / R.edgeChunk e := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hqp]
      have hdiv2 : ((r.1 % R.edgeChunk e) * R.w1 e + j.1) / R.w1 e = r.1 % R.edgeChunk e := by
        rw [mul_add_div_right hwp, Nat.div_eq_of_lt j.2, add_zero]
      have hmod2 : ((r.1 % R.edgeChunk e) * R.w1 e + j.1) % R.w1 e = j.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
      refine Prod.ext (Fin.ext ?_) ?_
      · dsimp only; rw [hmod1, hdiv2, mul_comm]; exact Nat.div_add_mod r.1 (R.edgeChunk e)
      · dsimp only; exact psigma_fin_ext rfl hmod2
    right_inv := fun ⟨⟨e, t⟩, hst, bit⟩ => by
      dsimp only
      have he : R.src1 e = su.1 := congrArg Sigma.fst hst
      have hdiv_t : t.1 / R.srcRatio e = su.2.1 := by
        rcases su with ⟨u, a⟩; dsimp only [srcStack] at hst he
        have h2 := (Sigma.ext_iff.mp hst).2; cases he
        exact congrArg Fin.val (eq_of_heq h2)
      have hcp : 0 < R.edgeChunk e := Nat.two_pow_pos _
      have hwp : 0 < R.w1 e := R.w1_pos e
      have hcr : bit.1 / R.w1 e < R.edgeChunk e := (Nat.div_lt_iff_lt_mul hwp).mpr bit.2
      have hdiv1 : ((t.1 % R.srcRatio e) * R.edgeChunk e + bit.1 / R.w1 e) / R.edgeChunk e = t.1 % R.srcRatio e := by
        rw [mul_add_div_right hcp, Nat.div_eq_of_lt hcr, add_zero]
      have hmod1 : ((t.1 % R.srcRatio e) * R.edgeChunk e + bit.1 / R.w1 e) % R.edgeChunk e = bit.1 / R.w1 e := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcr]
      have ht_eq : su.2.1 * R.srcRatio e + ((t.1 % R.srcRatio e) * R.edgeChunk e + bit.1 / R.w1 e) / R.edgeChunk e = t.1 := by
        rw [hdiv1, ← hdiv_t, mul_comm]; exact Nat.div_add_mod t.1 (R.srcRatio e)
      have hb_eq : ((t.1 % R.srcRatio e) * R.edgeChunk e + bit.1 / R.w1 e) % R.edgeChunk e * R.w1 e + bit.1 % R.w1 e = bit.1 := by
        rw [hmod1, mul_comm]; exact Nat.div_add_mod bit.1 (R.w1 e)
      exact psigma_fin_ext (P := fun se => R.srcStack se = su) (w := R.widthStack)
        (Sigma.ext rfl (heq_of_eq (Fin.ext ht_eq))) hb_eq }

/-- Destination-side stacking bijection at `(u, a)`. -/
private noncomputable def dstSideEquiv (su : R.StackV) :
    Fin (R.rep1 su.1) × (Σ' (e : R.BaseE) (_ : R.dst1 e = su.1), Fin (R.w1 e)) ≃
    Σ' (se : R.StackE) (_ : R.dstStack se = su), Fin (R.widthStack se) :=
  { toFun := fun ⟨r, ⟨e, he, j⟩⟩ =>
      have hr : r.1 < R.dstRatio e * R.edgeChunk e := by rw [R.dstRatio_mul_chunk e, he]; exact r.2
      have hcp : 0 < R.edgeChunk e := Nat.two_pow_pos _
      have hqp : r.1 / R.edgeChunk e < R.dstRatio e := (Nat.div_lt_iff_lt_mul hcp).mpr hr
      have ht : su.2.1 * R.dstRatio e + r.1 / R.edgeChunk e < R.edgeM e := by
        have ha : su.2.1 < R.s1 (R.dst1 e) := by rw [he]; exact su.2.2
        have hmul := R.s1_mul_dstRatio e
        have h1 : (su.2.1 + 1) * R.dstRatio e ≤ R.edgeM e := by
          rw [← hmul]; exact Nat.mul_le_mul_right _ ha
        rw [Nat.add_mul, one_mul] at h1; omega
      have hst : R.dstStack ⟨e, ⟨su.2.1 * R.dstRatio e + r.1 / R.edgeChunk e, ht⟩⟩ = su := by
        rcases su with ⟨u, a⟩; dsimp only [dstStack] at he ⊢
        refine Sigma.ext he ?_
        have hsr : 0 < R.dstRatio e := Nat.two_pow_pos _
        have hdiv : (a.1 * R.dstRatio e + r.1 / R.edgeChunk e) / R.dstRatio e = a.1 := by
          rw [mul_add_div_right hsr, Nat.div_eq_of_lt hqp, add_zero]
        cases he; exact heq_of_eq (Fin.ext hdiv)
      have hb : (r.1 % R.edgeChunk e) * R.w1 e + j.1 < R.widthStack ⟨e, ⟨su.2.1 * R.dstRatio e + r.1 / R.edgeChunk e, ht⟩⟩ := by
        dsimp only [widthStack]
        have hmod : r.1 % R.edgeChunk e < R.edgeChunk e := Nat.mod_lt _ hcp
        have h1 : (r.1 % R.edgeChunk e + 1) * R.w1 e ≤ R.edgeChunk e * R.w1 e :=
          Nat.mul_le_mul_right _ hmod
        rw [Nat.add_mul, one_mul] at h1; have := j.2; omega
      ⟨⟨e, ⟨su.2.1 * R.dstRatio e + r.1 / R.edgeChunk e, ht⟩⟩, hst,
        ⟨(r.1 % R.edgeChunk e) * R.w1 e + j.1, hb⟩⟩
    invFun := fun ⟨⟨e, t⟩, hst, bit⟩ =>
      have he : R.dst1 e = su.1 := congrArg Sigma.fst hst
      have hwp : 0 < R.w1 e := R.w1_pos e
      have hcr : bit.1 / R.w1 e < R.edgeChunk e := by
        rw [Nat.div_lt_iff_lt_mul hwp]; exact bit.2
      have hqr : t.1 % R.dstRatio e < R.dstRatio e := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hr : (t.1 % R.dstRatio e) * R.edgeChunk e + bit.1 / R.w1 e < R.rep1 su.1 := by
        rw [← he, ← R.dstRatio_mul_chunk e]
        have h1 : (t.1 % R.dstRatio e + 1) * R.edgeChunk e ≤ R.dstRatio e * R.edgeChunk e :=
          Nat.mul_le_mul_right _ hqr
        rw [Nat.add_mul, one_mul] at h1; omega
      (⟨(t.1 % R.dstRatio e) * R.edgeChunk e + bit.1 / R.w1 e, hr⟩,
       ⟨e, he, ⟨bit.1 % R.w1 e, Nat.mod_lt _ hwp⟩⟩)
    left_inv := fun ⟨r, ⟨e, he, j⟩⟩ => by
      dsimp only
      have hsr : 0 < R.dstRatio e := Nat.two_pow_pos _
      have hcp : 0 < R.edgeChunk e := Nat.two_pow_pos _
      have hwp : 0 < R.w1 e := R.w1_pos e
      have hr : r.1 < R.dstRatio e * R.edgeChunk e := by rw [R.dstRatio_mul_chunk e, he]; exact r.2
      have hqp : r.1 / R.edgeChunk e < R.dstRatio e := (Nat.div_lt_iff_lt_mul hcp).mpr hr
      have hmod1 : (su.2.1 * R.dstRatio e + r.1 / R.edgeChunk e) % R.dstRatio e = r.1 / R.edgeChunk e := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hqp]
      have hdiv2 : ((r.1 % R.edgeChunk e) * R.w1 e + j.1) / R.w1 e = r.1 % R.edgeChunk e := by
        rw [mul_add_div_right hwp, Nat.div_eq_of_lt j.2, add_zero]
      have hmod2 : ((r.1 % R.edgeChunk e) * R.w1 e + j.1) % R.w1 e = j.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
      refine Prod.ext (Fin.ext ?_) ?_
      · dsimp only; rw [hmod1, hdiv2, mul_comm]; exact Nat.div_add_mod r.1 (R.edgeChunk e)
      · dsimp only; exact psigma_fin_ext rfl hmod2
    right_inv := fun ⟨⟨e, t⟩, hst, bit⟩ => by
      dsimp only
      have he : R.dst1 e = su.1 := congrArg Sigma.fst hst
      have hdiv_t : t.1 / R.dstRatio e = su.2.1 := by
        rcases su with ⟨u, a⟩; dsimp only [dstStack] at hst he
        have h2 := (Sigma.ext_iff.mp hst).2; cases he
        exact congrArg Fin.val (eq_of_heq h2)
      have hcp : 0 < R.edgeChunk e := Nat.two_pow_pos _
      have hwp : 0 < R.w1 e := R.w1_pos e
      have hcr : bit.1 / R.w1 e < R.edgeChunk e := (Nat.div_lt_iff_lt_mul hwp).mpr bit.2
      have hdiv1 : ((t.1 % R.dstRatio e) * R.edgeChunk e + bit.1 / R.w1 e) / R.edgeChunk e = t.1 % R.dstRatio e := by
        rw [mul_add_div_right hcp, Nat.div_eq_of_lt hcr, add_zero]
      have hmod1 : ((t.1 % R.dstRatio e) * R.edgeChunk e + bit.1 / R.w1 e) % R.edgeChunk e = bit.1 / R.w1 e := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcr]
      have ht_eq : su.2.1 * R.dstRatio e + ((t.1 % R.dstRatio e) * R.edgeChunk e + bit.1 / R.w1 e) / R.edgeChunk e = t.1 := by
        rw [hdiv1, ← hdiv_t, mul_comm]; exact Nat.div_add_mod t.1 (R.dstRatio e)
      have hb_eq : ((t.1 % R.dstRatio e) * R.edgeChunk e + bit.1 / R.w1 e) % R.edgeChunk e * R.w1 e + bit.1 % R.w1 e = bit.1 := by
        rw [hmod1, mul_comm]; exact Nat.div_add_mod bit.1 (R.w1 e)
      exact psigma_fin_ext (P := fun se => R.dstStack se = su) (w := R.widthStack)
        (Sigma.ext rfl (heq_of_eq (Fin.ext ht_eq))) hb_eq }

private noncomputable def portStackEquiv (su : R.StackV) :
    Fin (R.rep1 su.1 * R.baseDeg1 su.1) ≃
    Fin (R.extDegStack su) ⊕
    (Σ' (se : R.StackE) (_ : R.srcStack se = su), Fin (R.widthStack se)) ⊕
    (Σ' (se : R.StackE) (_ : R.dstStack se = su), Fin (R.widthStack se)) :=
  finProdFinEquiv.symm.trans <|
  (Equiv.prodCongr (Equiv.refl _) (R.port1Equiv su.1)).trans <|
  (Equiv.prodSumDistrib _ _ _).trans <|
  Equiv.sumCongr finProdFinEquiv <|
    (Equiv.prodSumDistrib _ _ _).trans <|
    Equiv.sumCongr (R.srcSideEquiv su) (R.dstSideEquiv su)

private lemma evalStack_eq (x : Fin (R.B_0 * R.nExt) → Bool) :
    R.s_0 ^ R.B_0 *
      (∑ assign : (se : R.StackE) → Fin (R.widthStack se) → Bool,
        ∏ su : R.StackV,
          tensorPowFun (R.rep1 su.1) (r0BaseTab R.N (R.baseKind1 su.1)) (fun q =>
            match R.portStackEquiv su q with
            | Sum.inl p => x (R.extWireStack su p)
            | Sum.inr (Sum.inl ⟨se, _, b⟩) => assign se b
            | Sum.inr (Sum.inr ⟨se, _, b⟩) => assign se b)) =
    tensorPowFun R.B_0 R.N.eval x := by
  -- Bijection between `StackE` assignments and `Fin B_0 → BaseE` assignments
  let eAssign : ((se : R.StackE) → Fin (R.widthStack se) → Bool) ≃
      (Fin R.B_0 → (e : R.BaseE) → Fin (R.w1 e) → Bool) :=
    { toFun := fun a c e j =>
        let t : Fin (R.edgeM e) := ⟨c.1 / R.edgeChunk e, by
          have hcp : 0 < R.edgeChunk e := Nat.two_pow_pos _
          rw [Nat.div_lt_iff_lt_mul hcp, R.edgeM_mul_chunk e]; exact c.2⟩
        let bit : Fin (R.widthStack ⟨e, t⟩) := ⟨(c.1 % R.edgeChunk e) * R.w1 e + j.1, by
          dsimp only [widthStack]
          have hmod : c.1 % R.edgeChunk e < R.edgeChunk e := Nat.mod_lt _ (Nat.two_pow_pos _)
          have h1 : (c.1 % R.edgeChunk e + 1) * R.w1 e ≤ R.edgeChunk e * R.w1 e :=
            Nat.mul_le_mul_right _ hmod
          rw [Nat.add_mul, one_mul] at h1; have := j.2; omega⟩
        a ⟨e, t⟩ bit
      invFun := fun f ⟨e, t⟩ bit =>
        let c : Fin R.B_0 := ⟨t.1 * R.edgeChunk e + bit.1 / R.w1 e, by
          have hwp : 0 < R.w1 e := R.w1_pos e
          have hcr : bit.1 / R.w1 e < R.edgeChunk e := (Nat.div_lt_iff_lt_mul hwp).mpr bit.2
          have h1 : (t.1 + 1) * R.edgeChunk e ≤ R.B_0 := by
            rw [← R.edgeM_mul_chunk e]; exact Nat.mul_le_mul_right _ t.2
          rw [Nat.add_mul, one_mul] at h1; omega⟩
        f c e ⟨bit.1 % R.w1 e, Nat.mod_lt _ (R.w1_pos e)⟩
      left_inv := fun a => by
        funext ⟨e, t⟩ bit; dsimp only
        have hcp : 0 < R.edgeChunk e := Nat.two_pow_pos _
        have hwp : 0 < R.w1 e := R.w1_pos e
        have hcr : bit.1 / R.w1 e < R.edgeChunk e := (Nat.div_lt_iff_lt_mul hwp).mpr bit.2
        have ht' : (t.1 * R.edgeChunk e + bit.1 / R.w1 e) / R.edgeChunk e = t.1 := by
          rw [mul_add_div_right hcp, Nat.div_eq_of_lt hcr, add_zero]
        have hm' : (t.1 * R.edgeChunk e + bit.1 / R.w1 e) % R.edgeChunk e = bit.1 / R.w1 e := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcr]
        have hb' : (t.1 * R.edgeChunk e + bit.1 / R.w1 e) % R.edgeChunk e * R.w1 e + bit.1 % R.w1 e = bit.1 := by
          rw [hm', mul_comm]; exact Nat.div_add_mod bit.1 (R.w1 e)
        apply dep_fun_congr a
        · exact Sigma.ext rfl (heq_of_eq (Fin.ext ht'))
        · exact hb'
      right_inv := fun f => by
        funext c e j; dsimp only
        have hcp : 0 < R.edgeChunk e := Nat.two_pow_pos _
        have hwp : 0 < R.w1 e := R.w1_pos e
        have hdiv : ((c.1 % R.edgeChunk e) * R.w1 e + j.1) / R.w1 e = c.1 % R.edgeChunk e := by
          rw [mul_add_div_right hwp, Nat.div_eq_of_lt j.2, add_zero]
        have hmod : ((c.1 % R.edgeChunk e) * R.w1 e + j.1) % R.w1 e = j.1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
        have hc : (c.1 / R.edgeChunk e) * R.edgeChunk e + ((c.1 % R.edgeChunk e) * R.w1 e + j.1) / R.w1 e = c.1 := by
          rw [hdiv, mul_comm]; exact Nat.div_add_mod c.1 (R.edgeChunk e)
        congr 1
        · exact Fin.ext hc
        · exact Fin.ext hmod }
  rw [← Fintype.sum_equiv eAssign.symm _ _ (fun _ => rfl)]
  -- Match product over `StackV` to `∏ c : Fin B_0, ∏ u : BaseV`
  have hprod : ∀ f : Fin R.B_0 → (e : R.BaseE) → Fin (R.w1 e) → Bool,
      (∏ su : R.StackV,
        tensorPowFun (R.rep1 su.1) (r0BaseTab R.N (R.baseKind1 su.1)) (fun q =>
          match R.portStackEquiv su q with
          | Sum.inl p => x (R.extWireStack su p)
          | Sum.inr (Sum.inl ⟨se, _, b⟩) => eAssign.symm f se b
          | Sum.inr (Sum.inr ⟨se, _, b⟩) => eAssign.symm f se b)) =
      ∏ c : Fin R.B_0, ∏ u : R.BaseV,
        r0BaseTab R.N (R.baseKind1 u)
          (R.eval1Read (fun b => x (finProdFinEquiv (c, b))) (f c) u) := by
    intro f
    rw [Fintype.prod_sigma]
    rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin R.B_0))) (t := (Finset.univ : Finset R.BaseV))]
    refine Finset.prod_congr rfl fun u _ => ?_
    let eCopy : Fin (R.s1 u) × Fin (R.rep1 u) ≃ Fin R.B_0 :=
      finProdFinEquiv.trans (finCongr (R.s1_mul_rep1 u))
    rw [← Fintype.prod_equiv eCopy _ _ (fun _ => rfl), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ => ?_
    dsimp only [tensorPowFun]
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1; funext q
    have hcopy : (eCopy (a, r)).1 = a.1 * R.rep1 u + r.1 := by
      dsimp only [eCopy, Equiv.trans_apply, finCongr, Equiv.coe_fn_mk, Fin.cast, finProdFinEquiv]
      ring
    dsimp only [portStackEquiv, Equiv.trans_apply, eval1Read]
    rw [finProdFinEquiv.symm_apply_apply]
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
    cases hp : R.port1Equiv u q with
    | inl p =>
        simp only [Equiv.prodSumDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl]
        rcases u with v | rn | b | c
        · exact Fin.elim0 p
        · exact Fin.elim0 p
        · dsimp only [extWireStack]
          have hp0 : p.1 = 0 := by have := p.2; dsimp only [extDeg1] at this; omega
          congr 1; congr 1
          refine Prod.ext (Fin.ext ?_) rfl
          have hfp : (finProdFinEquiv (r, p)).1 = p.1 + R.extDeg1 (Sum.inr (Sum.inr (Sum.inl b))) * r.1 := rfl
          dsimp only; rw [hcopy, hfp, hp0]; dsimp only [extDeg1]; ring
        · exact Fin.elim0 p
    | inr side =>
        simp only [Equiv.prodSumDistrib_apply_right, Equiv.sumCongr_apply, Sum.map_inr]
        cases side with
        | inl pe =>
            rcases pe with ⟨e, he, j⟩
            simp only [Equiv.trans_apply, Equiv.prodSumDistrib_apply_left, Equiv.sumCongr_apply,
              Sum.map_inl, srcSideEquiv, Equiv.coe_fn_mk, eAssign, Equiv.coe_fn_symm_mk]
            have hwp : 0 < R.w1 e := R.w1_pos e
            have hcp : 0 < R.edgeChunk e := Nat.two_pow_pos _
            have hdiv : ((r.1 % R.edgeChunk e) * R.w1 e + j.1) / R.w1 e = r.1 % R.edgeChunk e := by
              rw [mul_add_div_right hwp, Nat.div_eq_of_lt j.2, add_zero]
            have hmod : ((r.1 % R.edgeChunk e) * R.w1 e + j.1) % R.w1 e = j.1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
            have hc_eq : (a.1 * R.srcRatio e + r.1 / R.edgeChunk e) * R.edgeChunk e +
                ((r.1 % R.edgeChunk e) * R.w1 e + j.1) / R.w1 e = (eCopy (a, r)).1 := by
              rw [hdiv, hcopy, Nat.add_mul, mul_assoc, R.srcRatio_mul_chunk e, he, add_assoc]
              congr 1; rw [mul_comm]; exact Nat.div_add_mod r.1 (R.edgeChunk e)
            have hcf : (⟨(a.1 * R.srcRatio e + r.1 / R.edgeChunk e) * R.edgeChunk e +
                ((r.1 % R.edgeChunk e) * R.w1 e + j.1) / R.w1 e, by rw [hc_eq]; exact (eCopy (a, r)).2⟩ : Fin R.B_0) = eCopy (a, r) :=
              Fin.ext hc_eq
            have hjf : (⟨((r.1 % R.edgeChunk e) * R.w1 e + j.1) % R.w1 e, by rw [hmod]; exact j.2⟩ : Fin (R.w1 e)) = j :=
              Fin.ext hmod
            rw [hcf, hjf]
        | inr pe =>
            rcases pe with ⟨e, he, j⟩
            simp only [Equiv.trans_apply, Equiv.prodSumDistrib_apply_right, Equiv.sumCongr_apply,
              Sum.map_inr, dstSideEquiv, Equiv.coe_fn_mk, eAssign, Equiv.coe_fn_symm_mk]
            have hwp : 0 < R.w1 e := R.w1_pos e
            have hcp : 0 < R.edgeChunk e := Nat.two_pow_pos _
            have hdiv : ((r.1 % R.edgeChunk e) * R.w1 e + j.1) / R.w1 e = r.1 % R.edgeChunk e := by
              rw [mul_add_div_right hwp, Nat.div_eq_of_lt j.2, add_zero]
            have hmod : ((r.1 % R.edgeChunk e) * R.w1 e + j.1) % R.w1 e = j.1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
            have hc_eq : (a.1 * R.dstRatio e + r.1 / R.edgeChunk e) * R.edgeChunk e +
                ((r.1 % R.edgeChunk e) * R.w1 e + j.1) / R.w1 e = (eCopy (a, r)).1 := by
              rw [hdiv, hcopy, Nat.add_mul, mul_assoc, R.dstRatio_mul_chunk e, he, add_assoc]
              congr 1; rw [mul_comm]; exact Nat.div_add_mod r.1 (R.edgeChunk e)
            have hcf : (⟨(a.1 * R.dstRatio e + r.1 / R.edgeChunk e) * R.edgeChunk e +
                ((r.1 % R.edgeChunk e) * R.w1 e + j.1) / R.w1 e, by rw [hc_eq]; exact (eCopy (a, r)).2⟩ : Fin R.B_0) = eCopy (a, r) :=
              Fin.ext hc_eq
            have hjf : (⟨((r.1 % R.edgeChunk e) * R.w1 e + j.1) % R.w1 e, by rw [hmod]; exact j.2⟩ : Fin (R.w1 e)) = j :=
              Fin.ext hmod
            rw [hcf, hjf]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun c fc => ∏ u : R.BaseV,
    r0BaseTab R.N (R.baseKind1 u) (R.eval1Read (fun b => x (finProdFinEquiv (c, b))) fc u))]
  dsimp only [tensorPowFun]
  have hs : R.s_0 ^ R.B_0 = ∏ _c : Fin R.B_0, R.s_0 := by simp
  rw [hs, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => R.eval1_eq _

private noncomputable def reindexSide {E₁ E₂ : Type*} {V₁ V₂ : Type*}
    (eE : E₁ ≃ E₂) (eV : V₁ ≃ V₂)
    (end1 : E₁ → V₁) (w1 : E₁ → ℕ) (u : V₂) :
    (Σ' (se : E₁) (_ : end1 se = eV.symm u), Fin (w1 se)) ≃
    (Σ' (e : E₂) (_ : eV (end1 (eE.symm e)) = u), Fin (w1 (eE.symm e))) :=
  { toFun := fun ⟨se, hs, b⟩ =>
      ⟨eE se, by rw [Equiv.symm_apply_apply, hs, Equiv.apply_symm_apply],
        b.cast (by rw [Equiv.symm_apply_apply])⟩
    invFun := fun ⟨e, hs, b⟩ =>
      ⟨eE.symm e, eV.injective (hs.trans (Equiv.apply_symm_apply eV u).symm), b⟩
    left_inv := fun ⟨se, hs, b⟩ => by dsimp only; exact psigma_fin_ext (Equiv.symm_apply_apply eE se) rfl
    right_inv := fun ⟨e, hs, b⟩ => by dsimp only; exact psigma_fin_ext (Equiv.apply_symm_apply eE e) rfl }

private lemma reindexPort_read {E₁ E₂ : Type*} {V₁ V₂ : Type*} {nE : ℕ}
    (eE : E₁ ≃ E₂) (eV : V₁ ≃ V₂)
    (src1 dst1 : E₁ → V₁) (w1 : E₁ → ℕ)
    (u : V₂) (extW : Fin nE → Bool)
    (assign : (se : E₁) → Fin (w1 se) → Bool)
    (t : Fin nE ⊕ (Σ' (se : E₁) (_ : src1 se = eV.symm u), Fin (w1 se)) ⊕
         (Σ' (se : E₁) (_ : dst1 se = eV.symm u), Fin (w1 se))) :
    (match (Equiv.sumCongr (Equiv.refl (Fin nE))
        (Equiv.sumCongr (reindexSide eE eV src1 w1 u) (reindexSide eE eV dst1 w1 u))) t with
      | Sum.inl p => extW p
      | Sum.inr (Sum.inl ⟨e, _, b⟩) => assign (eE.symm e) b
      | Sum.inr (Sum.inr ⟨e, _, b⟩) => assign (eE.symm e) b) =
    (match t with
      | Sum.inl p => extW p
      | Sum.inr (Sum.inl ⟨se, _, b⟩) => assign se b
      | Sum.inr (Sum.inr ⟨se, _, b⟩) => assign se b) := by
  rcases t with p | ⟨se, hs, b⟩ | ⟨se, hd, b⟩
  · rfl
  · exact dep_fun_congr assign (Equiv.symm_apply_apply eE se) rfl
  · exact dep_fun_congr assign (Equiv.symm_apply_apply eE se) rfl

end Round0Data

/-- Part 1: Round-0 balanced binary relay tree + dyadic interval stacking. -/
private theorem round0_dyadic_stack (K : Type) [Field K] (nExt m B_in : ℕ)
    (hm : 1 ≤ m) (hB : 1 ≤ B_in) (N : TensorNet K nExt)
    (hsize : N.size ≤ m) (hdeg : ∀ v : Fin N.numVerts, N.deg v ≤ B_in) :
    let T_0 : ℕ := 2 ^ (Nat.clog 2 (2 * B_in + 1) + 2)
    let B_0 : ℕ := T_0 / 2
    ∃ (s_0 : K) (H_0 E_0 : ℕ)
      (adj : Fin H_0 → Fin H_0 → Bool)
      (isAnchor : Fin H_0 → Bool)
      (extDeg : Fin H_0 → ℕ)
      (extWire : ∀ u : Fin H_0, Fin (extDeg u) → Fin (B_0 * nExt))
      (src dst : Fin E_0 → Fin H_0)
      (width : Fin E_0 → ℕ)
      (rep : Fin H_0 → ℕ)
      (baseKind : Fin H_0 → Fin N.numVerts ⊕ (ℕ × ℕ) ⊕ Unit)
      (portEquiv : ∀ u : Fin H_0,
        Fin (rep u * r0BaseDeg N (baseKind u)) ≃
          Fin (extDeg u) ⊕
          (Σ' (e : Fin E_0) (_ : src e = u), Fin (width e)) ⊕
          (Σ' (e : Fin E_0) (_ : dst e = u), Fin (width e))),
      let deg_0 (u : Fin H_0) : ℕ :=
        extDeg u +
        (∑ e ∈ Finset.univ.filter (fun e => src e = u), width e) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = u), width e)
      H_0 ≤ 32 * m * (Nat.log 2 (B_in + 1) + 3) ∧
      (∀ h₁ h₂, adj h₁ h₂ = adj h₂ h₁) ∧
      (∀ h₁, adj h₁ h₁ = false) ∧
      (∀ h₁, (Finset.univ.filter fun h₂ => adj h₁ h₂ = true).card ≤ 12) ∧
      (∀ h₁, (Finset.univ.filter fun e => src e = h₁).card +
             (Finset.univ.filter fun e => dst e = h₁).card ≤ 12) ∧
      (∀ e, src e ≠ dst e ∧ adj (src e) (dst e) = true) ∧
      (∀ u₁ p₁ u₂ p₂, extWire u₁ p₁ = extWire u₂ p₂ →
        (⟨u₁, p₁⟩ : Σ u, Fin (extDeg u)) = ⟨u₂, p₂⟩) ∧
      (∀ u, isAnchor u = false → extDeg u = 0) ∧
      (Finset.univ.filter fun u => isAnchor u = true).card ≤ 2 * nExt ∧
      (∀ u, 1 ≤ rep u ∧ rep u ≤ B_0) ∧
      (∀ u, T_0 / 4 ≤ deg_0 u ∧ deg_0 u ≤ T_0 / 2) ∧
      (∀ u, isAnchor u = true → extDeg u = B_0 / 2 ∧ deg_0 u = B_0) ∧
      (∀ u, deg_0 u = rep u * r0BaseDeg N (baseKind u)) ∧
      (∀ x : Fin (B_0 * nExt) → Bool,
        s_0 ^ B_0 *
          (∑ assign : (e : Fin E_0) → Fin (width e) → Bool,
            ∏ u : Fin H_0,
              tensorPowFun (rep u) (r0BaseTab N (baseKind u)) (fun q =>
                match portEquiv u q with
                | Sum.inl p => x (extWire u p)
                | Sum.inr (Sum.inl ⟨e, _, b⟩) => assign e b
                | Sum.inr (Sum.inr ⟨e, _, b⟩) => assign e b)) =
        tensorPowFun B_0 N.eval x) := by
  let R : Round0Data K := ⟨nExt, m, B_in, hm, hB, N, hsize, hdeg⟩
  let eV : R.StackV ≃ Fin (Fintype.card R.StackV) := Fintype.equivFin R.StackV
  let eE : R.StackE ≃ Fin (Fintype.card R.StackE) := Fintype.equivFin R.StackE
  let srcF : Fin (Fintype.card R.StackE) → Fin (Fintype.card R.StackV) := fun e => eV (R.srcStack (eE.symm e))
  let dstF : Fin (Fintype.card R.StackE) → Fin (Fintype.card R.StackV) := fun e => eV (R.dstStack (eE.symm e))
  let widthF : Fin (Fintype.card R.StackE) → ℕ := fun e => R.widthStack (eE.symm e)
  let portEqF : ∀ u : Fin (Fintype.card R.StackV),
      Fin (R.rep1 (eV.symm u).1 * r0BaseDeg N (R.baseKind1 (eV.symm u).1)) ≃
        Fin (R.extDegStack (eV.symm u)) ⊕
        (Σ' (e : Fin (Fintype.card R.StackE)) (_ : srcF e = u), Fin (widthF e)) ⊕
        (Σ' (e : Fin (Fintype.card R.StackE)) (_ : dstF e = u), Fin (widthF e)) := fun u =>
    (R.portStackEquiv (eV.symm u)).trans <|
    Equiv.sumCongr (Equiv.refl _) <|
    Equiv.sumCongr
      (Round0Data.reindexSide eE eV R.srcStack R.widthStack u)
      (Round0Data.reindexSide eE eV R.dstStack R.widthStack u)
  refine ⟨R.s_0, Fintype.card R.StackV, Fintype.card R.StackE,
    fun h₁ h₂ => R.adjStack (eV.symm h₁) (eV.symm h₂),
    fun u => R.isAnc1 (eV.symm u).1,
    fun u => R.extDegStack (eV.symm u),
    fun u p => R.extWireStack (eV.symm u) p,
    srcF, dstF, widthF,
    fun u => R.rep1 (eV.symm u).1,
    fun u => R.baseKind1 (eV.symm u).1,
    portEqF, ?_⟩
  have hdeg_eq : ∀ u : Fin (Fintype.card R.StackV),
      R.extDegStack (eV.symm u) +
        (∑ e ∈ Finset.univ.filter (fun e => srcF e = u), widthF e) +
        (∑ e ∈ Finset.univ.filter (fun e => dstF e = u), widthF e) =
      R.rep1 (eV.symm u).1 * r0BaseDeg N (R.baseKind1 (eV.symm u).1) := by
    intro u
    have hcard := Fintype.card_congr (portEqF u)
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin] at hcard
    have hS : Fintype.card (Σ' (e : Fin (Fintype.card R.StackE)) (_ : srcF e = u), Fin (widthF e)) =
        ∑ e ∈ Finset.univ.filter (fun e => srcF e = u), widthF e := by
      have e1 : (Σ' (e : Fin (Fintype.card R.StackE)) (_ : srcF e = u), Fin (widthF e)) ≃
          Σ e : { e : Fin (Fintype.card R.StackE) // srcF e = u }, Fin (widthF e.1) :=
        { toFun := fun ⟨e, h, b⟩ => ⟨⟨e, h⟩, b⟩
          invFun := fun ⟨⟨e, h⟩, b⟩ => ⟨e, h, b⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e1, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact (Finset.sum_subtype (Finset.univ.filter fun e => srcF e = u) (fun _ => by simp) widthF).symm
    have hD : Fintype.card (Σ' (e : Fin (Fintype.card R.StackE)) (_ : dstF e = u), Fin (widthF e)) =
        ∑ e ∈ Finset.univ.filter (fun e => dstF e = u), widthF e := by
      have e1 : (Σ' (e : Fin (Fintype.card R.StackE)) (_ : dstF e = u), Fin (widthF e)) ≃
          Σ e : { e : Fin (Fintype.card R.StackE) // dstF e = u }, Fin (widthF e.1) :=
        { toFun := fun ⟨e, h, b⟩ => ⟨⟨e, h⟩, b⟩
          invFun := fun ⟨⟨e, h⟩, b⟩ => ⟨e, h, b⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e1, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact (Finset.sum_subtype (Finset.univ.filter fun e => dstF e = u) (fun _ => by simp) widthF).symm
    rw [hS, hD] at hcard; omega
  refine ⟨R.card_StackV_le,
    fun h₁ h₂ => R.adjStack_symm _ _,
    fun h₁ => R.adjStack_irrefl _,
    ?_, ?_, ?_, ?_, ?_, ?_,
    fun u => R.rep1_bounds _,
    fun u => by dsimp only; rw [hdeg_eq u]; exact R.deg0_bounds _,
    ?_, hdeg_eq, ?_⟩
  · intro h₁
    have hbij : (Finset.univ.filter fun h₂ => R.adjStack (eV.symm h₁) (eV.symm h₂) = true).card =
        (Finset.univ.filter fun v : R.StackV => R.adjStack (eV.symm h₁) v = true).card := by
      refine Finset.card_bij (fun h₂ _ => eV.symm h₂)
        (fun h₂ hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩)
        (fun _ _ _ _ h => eV.symm.injective h)
        (fun v hv => ⟨eV v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Equiv.symm_apply_apply]; exact (Finset.mem_filter.mp hv).2⟩, Equiv.symm_apply_apply _ _⟩)
    rw [hbij]; exact R.adjStack_deg_le_twelve _
  · intro h₁
    have hbij1 : (Finset.univ.filter fun e => srcF e = h₁).card =
        (Finset.univ.filter fun se : R.StackE => R.srcStack se = eV.symm h₁).card := by
      refine Finset.card_bij (fun e _ => eE.symm e)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp he).2; dsimp only [srcF] at this
          exact eV.injective (this.trans (Equiv.apply_symm_apply eV h₁).symm)⟩)
        (fun _ _ _ _ h => eE.symm.injective h)
        (fun se hse => ⟨eE se, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [srcF]; rw [Equiv.symm_apply_apply, (Finset.mem_filter.mp hse).2, Equiv.apply_symm_apply]⟩,
          Equiv.symm_apply_apply _ _⟩)
    have hbij2 : (Finset.univ.filter fun e => dstF e = h₁).card =
        (Finset.univ.filter fun se : R.StackE => R.dstStack se = eV.symm h₁).card := by
      refine Finset.card_bij (fun e _ => eE.symm e)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp he).2; dsimp only [dstF] at this
          exact eV.injective (this.trans (Equiv.apply_symm_apply eV h₁).symm)⟩)
        (fun _ _ _ _ h => eE.symm.injective h)
        (fun se hse => ⟨eE se, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [dstF]; rw [Equiv.symm_apply_apply, (Finset.mem_filter.mp hse).2, Equiv.apply_symm_apply]⟩,
          Equiv.symm_apply_apply _ _⟩)
    rw [hbij1, hbij2]; exact R.incStackEdges_card_le_twelve _
  · intro e
    refine ⟨fun h => R.srcStack_ne_dstStack (eE.symm e) (eV.injective h), ?_⟩
    dsimp only [srcF, dstF]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Round0Data.adjStack, decide_eq_true_iff]
    exact ⟨eE.symm e, Or.inl ⟨rfl, rfl⟩⟩
  · intro u₁ p₁ u₂ p₂ h
    have hst := R.extWireStack_inj (eV.symm u₁) p₁ (eV.symm u₂) p₂ h
    rcases Sigma.ext_iff.mp hst with ⟨hu, hp⟩
    have hu' : u₁ = u₂ := eV.symm.injective hu
    subst hu'; exact Sigma.ext rfl hp
  · intro u hu
    dsimp only [Round0Data.extDegStack] at hu ⊢
    rcases heq : (eV.symm u).1 with v | r | b | c
    · simp [Round0Data.extDeg1]
    · simp [Round0Data.extDeg1]
    · rw [heq] at hu; simp [Round0Data.isAnc1] at hu
    · simp [Round0Data.extDeg1]
  · have hbij : (Finset.univ.filter fun u => R.isAnc1 (eV.symm u).1 = true).card =
        (Finset.univ.filter fun su : R.StackV => R.isAnc1 su.1 = true).card := by
      refine Finset.card_bij (fun u _ => eV.symm u)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => eV.symm.injective h)
        (fun su hsu => ⟨eV su, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Equiv.symm_apply_apply]; exact (Finset.mem_filter.mp hsu).2⟩, Equiv.symm_apply_apply _ _⟩)
    rw [hbij]; exact R.card_anc_StackV_le
  · intro u hu
    dsimp only at hu ⊢
    rw [hdeg_eq u]
    rcases heq : (eV.symm u).1 with v | r | b | c
    · rw [heq] at hu; simp [Round0Data.isAnc1] at hu
    · rw [heq] at hu; simp [Round0Data.isAnc1] at hu
    · have hk : R.k1 (Sum.inr (Sum.inr (Sum.inl b))) = 1 := by
        dsimp only [Round0Data.k1, Round0Data.baseDeg1, r0BaseDeg, Round0Data.baseKind1]; decide
      have hrep : R.rep1 (Sum.inr (Sum.inr (Sum.inl b))) = R.B_0 / 2 := by
        dsimp only [Round0Data.rep1]
        rw [hk, Nat.add_sub_cancel, R.B_0_eq, pow_succ]; omega
      have hB2 : 2 * (R.B_0 / 2) = R.B_0 := by rw [R.B_0_eq, pow_succ]; omega
      dsimp only [Round0Data.extDegStack]
      rw [heq, hrep]
      dsimp only [Round0Data.extDeg1, Round0Data.baseKind1, r0BaseDeg]
      change R.B_0 / 2 * 1 = R.B_0 / 2 ∧ R.B_0 / 2 * (2 * (1 + 0)) = R.B_0
      exact ⟨mul_one _, by omega⟩
    · rw [heq] at hu; simp [Round0Data.isAnc1] at hu
  · intro x
    dsimp only
    let eA : ((e : Fin (Fintype.card R.StackE)) → Fin (widthF e) → Bool) ≃
        ((se : R.StackE) → Fin (R.widthStack se) → Bool) :=
      { toFun := fun a se b => a (eE se) (b.cast (by dsimp only [widthF]; rw [Equiv.symm_apply_apply]))
        invFun := fun a e b => a (eE.symm e) b
        left_inv := fun a => by
          funext e b; exact dep_fun_congr a (Equiv.apply_symm_apply eE e) rfl
        right_inv := fun a => by
          funext se b; exact dep_fun_congr a (Equiv.symm_apply_apply eE se) rfl }
    rw [← Fintype.sum_equiv eA.symm _ _ (fun _ => rfl)]
    rw [← R.evalStack_eq x]
    congr 1
    refine Finset.sum_congr rfl fun assign _ => ?_
    rw [← Fintype.prod_equiv eV.symm _ _ (fun _ => rfl)]
    refine Finset.prod_congr rfl fun u _ => ?_
    congr 1; funext q
    dsimp only [portEqF, Equiv.trans_apply, eA, Equiv.coe_fn_symm_mk]
    generalize R.portStackEquiv (eV.symm u) q = t
    rcases t with p | ⟨se, hs, b⟩ | ⟨se, hd, b⟩
    · rfl
    · exact dep_fun_congr assign (Equiv.symm_apply_apply eE se) rfl
    · exact dep_fun_congr assign (Equiv.symm_apply_apply eE se) rfl

end SimpleOmega94.CompressionRound0

open SimpleOmega94

theorem solution :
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
    ∀ (K : Type) [Field K] (nExt m B_in : ℕ),
      1 ≤ m → 1 ≤ B_in →
      ∀ (N : TensorNet K nExt),
        N.size ≤ m →
        (∀ v : Fin N.numVerts, N.deg v ≤ B_in) →
        let T_0 : ℕ := 2 ^ (Nat.clog 2 (2 * B_in + 1) + 2)
        let B_0 : ℕ := T_0 / 2
        let baseDeg (k : Fin N.numVerts ⊕ (ℕ × ℕ) ⊕ Unit) : ℕ :=
          match k with
          | Sum.inl v₀ => N.deg v₀
          | Sum.inr (Sum.inl (wL, wR)) => 2 * (wL + wR)
          | Sum.inr (Sum.inr ()) => 1
        let baseTab : ∀ k : Fin N.numVerts ⊕ (ℕ × ℕ) ⊕ Unit, (Fin (baseDeg k) → Bool) → K := fun k =>
          match k with
          | Sum.inl v₀ => N.table v₀
          | Sum.inr (Sum.inl (wL, wR)) => relaySplitTab K 0 wL wR
          | Sum.inr (Sum.inr ()) => fun _ => 1
        ∃ (s_0 : K) (H_0 E_0 : ℕ)
          (adj : Fin H_0 → Fin H_0 → Bool)
          (isAnchor : Fin H_0 → Bool)
          (extDeg : Fin H_0 → ℕ)
          (extWire : ∀ u : Fin H_0, Fin (extDeg u) → Fin (B_0 * nExt))
          (src dst : Fin E_0 → Fin H_0)
          (width : Fin E_0 → ℕ)
          (rep : Fin H_0 → ℕ)
          (baseKind : Fin H_0 → Fin N.numVerts ⊕ (ℕ × ℕ) ⊕ Unit)
          (portEquiv : ∀ u : Fin H_0,
            Fin (rep u * baseDeg (baseKind u)) ≃
              Fin (extDeg u) ⊕
              (Σ' (e : Fin E_0) (_ : src e = u), Fin (width e)) ⊕
              (Σ' (e : Fin E_0) (_ : dst e = u), Fin (width e))),
          let deg_0 (u : Fin H_0) : ℕ :=
            extDeg u +
            (∑ e ∈ Finset.univ.filter (fun e => src e = u), width e) +
            (∑ e ∈ Finset.univ.filter (fun e => dst e = u), width e)
          H_0 ≤ 32 * m * (Nat.log 2 (B_in + 1) + 3) ∧
          (∀ h₁ h₂, adj h₁ h₂ = adj h₂ h₁) ∧
          (∀ h₁, adj h₁ h₁ = false) ∧
          (∀ h₁, (Finset.univ.filter fun h₂ => adj h₁ h₂ = true).card ≤ 12) ∧
          (∀ h₁, (Finset.univ.filter fun e => src e = h₁).card +
                 (Finset.univ.filter fun e => dst e = h₁).card ≤ 12) ∧
          (∀ e, src e ≠ dst e ∧ adj (src e) (dst e) = true) ∧
          (∀ u₁ p₁ u₂ p₂, extWire u₁ p₁ = extWire u₂ p₂ →
            (⟨u₁, p₁⟩ : Σ u, Fin (extDeg u)) = ⟨u₂, p₂⟩) ∧
          (∀ u, isAnchor u = false → extDeg u = 0) ∧
          (Finset.univ.filter fun u => isAnchor u = true).card ≤ 2 * nExt ∧
          (∀ u, 1 ≤ rep u ∧ rep u ≤ B_0) ∧
          (∀ u, T_0 / 4 ≤ deg_0 u ∧ deg_0 u ≤ T_0 / 2) ∧
          (∀ u, isAnchor u = true → extDeg u = B_0 / 2 ∧ deg_0 u = B_0) ∧
          (∀ u, deg_0 u = rep u * baseDeg (baseKind u)) ∧
          (∀ x : Fin (B_0 * nExt) → Bool,
            s_0 ^ B_0 *
              (∑ assign : (e : Fin E_0) → Fin (width e) → Bool,
                ∏ u : Fin H_0,
                  tensorPowFun (rep u) (baseTab (baseKind u)) (fun q =>
                    match portEquiv u q with
                    | Sum.inl p => x (extWire u p)
                    | Sum.inr (Sum.inl ⟨e, _, b⟩) => assign e b
                    | Sum.inr (Sum.inr ⟨e, _, b⟩) => assign e b)) =
            tensorPowFun B_0 N.eval x) := by
  exact SimpleOmega94.CompressionRound0.round0_dyadic_stack
