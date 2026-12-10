-- Prove2me | solution 1 for OneTwoThree.Weighting.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T02:05:06.294986+00:00
-- url     : https://prove2.me/submissions/89adda09-c79a-4f96-a733-063521d54d70

import Mathlib
import Definitions.hex_f4.hex_81.Def_OneTwoThree_Weighting_STFlow
import Definitions.hex_82.hex_bc.Def_OneTwoThree_Weighting_AuxNetwork

open Finset SimpleGraph OneTwoThree.Weighting

namespace OneTwoThreePortLem4

section MaxFlowMinCut

variable {N α : Type*} [DecidableEq N] [Fintype α]
variable (tail head : α → N) (cap : α → ℕ) (s t : N)

private def netOutflow (φ : α → ℕ) (x : N) : ℤ :=
  (∑ a ∈ univ.filter (fun a => tail a = x), (φ a : ℤ)) -
    ∑ a ∈ univ.filter (fun a => head a = x), (φ a : ℤ)

private lemma netOutflow_eq_zero_of_isSTFlow {φ : α → ℕ}
    (hφ : IsSTFlow tail head cap s t φ) {x : N} (hxs : x ≠ s) (hxt : x ≠ t) :
    netOutflow tail head φ x = 0 := by
  unfold netOutflow
  have h := hφ.2 x hxs hxt
  have hz : (∑ a ∈ univ.filter (fun a => head a = x), (φ a : ℤ)) =
      ∑ a ∈ univ.filter (fun a => tail a = x), (φ a : ℤ) := by
    exact_mod_cast h
  omega

private lemma flowValue_le_sum_cap {φ : α → ℕ} (hφ : IsSTFlow tail head cap s t φ) :
    flowValue tail head s φ ≤ ∑ a : α, (cap a : ℤ) := by
  unfold flowValue
  have h1 : ∑ a ∈ univ.filter (fun a => tail a = s), (φ a : ℤ) ≤ ∑ a : α, (cap a : ℤ) := by
    calc
      ∑ a ∈ univ.filter (fun a => tail a = s), (φ a : ℤ)
        ≤ ∑ a ∈ univ.filter (fun a => tail a = s), (cap a : ℤ) :=
            Finset.sum_le_sum fun a _ => by exact_mod_cast hφ.1 a
      _ ≤ ∑ a : α, (cap a : ℤ) :=
            Finset.sum_le_univ_sum_of_nonneg fun a => Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ ∑ a ∈ univ.filter (fun a => head a = s), (φ a : ℤ) :=
    Finset.sum_nonneg fun a _ => Int.natCast_nonneg _
  omega

variable [Fintype N] [DecidableEq α]

omit [Fintype N] [DecidableEq α] in
private lemma sum_netOutflow_eq_cut (φ : α → ℕ) (X : Finset N) :
    ∑ x ∈ X, netOutflow tail head φ x =
      (∑ a ∈ univ.filter (fun a => tail a ∈ X ∧ head a ∉ X), (φ a : ℤ)) -
        ∑ a ∈ univ.filter (fun a => tail a ∉ X ∧ head a ∈ X), (φ a : ℤ) := by
  have h1 : ∀ x : N,
      (∑ a ∈ univ.filter (fun a => tail a = x), (φ a : ℤ)) =
        ∑ a : α, if tail a = x then (φ a : ℤ) else 0 := fun x => by
    rw [Finset.sum_filter]
  have h2 : ∀ x : N,
      (∑ a ∈ univ.filter (fun a => head a = x), (φ a : ℤ)) =
        ∑ a : α, if head a = x then (φ a : ℤ) else 0 := fun x => by
    rw [Finset.sum_filter]
  calc
    ∑ x ∈ X, netOutflow tail head φ x
      = ∑ x ∈ X, ((∑ a : α, if tail a = x then (φ a : ℤ) else 0) -
          ∑ a : α, if head a = x then (φ a : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [netOutflow, h1, h2]
    _ = (∑ x ∈ X, ∑ a : α, if tail a = x then (φ a : ℤ) else 0) -
          ∑ x ∈ X, ∑ a : α, if head a = x then (φ a : ℤ) else 0 := by
            rw [Finset.sum_sub_distrib]
    _ = (∑ a : α, ∑ x ∈ X, if tail a = x then (φ a : ℤ) else 0) -
          ∑ a : α, ∑ x ∈ X, if head a = x then (φ a : ℤ) else 0 := by
            rw [Finset.sum_comm, Finset.sum_comm (s := X)]
    _ = ∑ a : α, ((if tail a ∈ X then (φ a : ℤ) else 0) -
          if head a ∈ X then (φ a : ℤ) else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    _ = ∑ a : α, ((if tail a ∈ X ∧ head a ∉ X then (φ a : ℤ) else 0) -
          if tail a ∉ X ∧ head a ∈ X then (φ a : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ht : tail a ∈ X <;> by_cases hh : head a ∈ X <;> simp [ht, hh]
    _ = (∑ a ∈ univ.filter (fun a => tail a ∈ X ∧ head a ∉ X), (φ a : ℤ)) -
          ∑ a ∈ univ.filter (fun a => tail a ∉ X ∧ head a ∈ X), (φ a : ℤ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]

private def resAdj (φ : α → ℕ) (u v : N) : Prop :=
  ∃ a : α, (tail a = u ∧ head a = v ∧ φ a < cap a) ∨ (head a = u ∧ tail a = v ∧ 0 < φ a)

omit [Fintype α] [Fintype N] [DecidableEq α] in
private lemma exists_nodup_res_chain (φ : α → ℕ) {u v : N}
    (h : Relation.ReflTransGen (resAdj tail head cap φ) u v) :
    ∃ l : List N, l.Nodup ∧ l.IsChain (resAdj tail head cap φ) ∧
      l.head? = some u ∧ l.getLast? = some v := by
  have hex : ∃ n : ℕ, ∃ l : List N, l.length = n ∧ l.IsChain (resAdj tail head cap φ) ∧
      l.head? = some u ∧ l.getLast? = some v := by
    induction h with
    | refl =>
      exact ⟨1, [u], rfl, List.isChain_singleton u, rfl, rfl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨n, l, _, hch, hhd, hlast⟩
      refine ⟨(l ++ [c]).length, l ++ [c], rfl, ?_, ?_, ?_⟩
      · cases l with
        | nil => simp at hlast
        | cons x xs =>
          rw [List.isChain_append]
          refine ⟨hch, List.isChain_singleton c, ?_⟩
          intro y hy z hz
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          subst hz
          have hyb : y = b := by
            rw [Option.mem_def] at hy
            rw [hy] at hlast
            exact Option.some.inj hlast
          exact hyb ▸ hbc
      · cases l with
        | nil => simp at hhd
        | cons x xs => simpa using hhd
      · simp
  classical
  obtain ⟨l, hlen, hch, hhd, hlast⟩ := Nat.find_spec hex
  have hmin : ∀ l' : List N, l'.IsChain (resAdj tail head cap φ) →
      l'.head? = some u → l'.getLast? = some v → l.length ≤ l'.length := by
    intro l' hch' hhd' hlast'
    rw [hlen]
    exact Nat.find_min' hex ⟨l', rfl, hch', hhd', hlast'⟩
  refine ⟨l, ?_, hch, hhd, hlast⟩
  by_contra hnd
  rw [List.nodup_iff_injective_getElem] at hnd
  unfold Function.Injective at hnd
  push Not at hnd
  obtain ⟨i, j, heq, hne⟩ := hnd
  wlog hij : i.1 < j.1 generalizing i j
  · have hji : j.1 < i.1 := by
      have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      omega
    exact this j i heq.symm hne.symm hji
  let l' : List N := l.take i.1 ++ l.drop j.1
  have hl'_len : l'.length < l.length := by
    simp only [l', List.length_append, List.length_take, List.length_drop]
    have hi : i.1 < l.length := i.2
    have hj : j.1 < l.length := j.2
    omega
  have hl'_hd : l'.head? = some u := by
    by_cases hi0 : i.1 = 0
    · have htake : l.take i.1 = [] := by simp [hi0]
      simp only [l', htake, List.nil_append]
      rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem j.2,
        ← heq]
      have h0lt : 0 < l.length := by omega
      have hhd0 : l[0] = u := by
        have := List.head?_eq_getElem? (l := l)
        rw [List.getElem?_eq_getElem h0lt, hhd] at this
        exact (Option.some.inj this).symm
      have hi_eq : l[i.1] = l[0] := by congr 1
      rw [hi_eq, hhd0]
    · have htake_ne : l.take i.1 ≠ [] := by
        intro h0
        have := congr_arg List.length h0
        simp only [List.length_take, List.length_nil] at this
        omega
      rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_take]
      simp [hi0, hhd]
  have hl'_last : l'.getLast? = some v := by
    have hdrop_ne : l.drop j.1 ≠ [] := by
      intro h0
      have := congr_arg List.length h0
      simp only [List.length_drop, List.length_nil] at this
      omega
    rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop]
    have hlt : j.1 < l.length := j.2
    simp [Nat.not_le.mpr hlt, hlast]
  have hl'_ch : l'.IsChain (resAdj tail head cap φ) := by
    rw [List.isChain_append]
    refine ⟨hch.take i.1, hch.drop j.1, ?_⟩
    intro x hx y hy
    have hi_pos : 0 < i.1 := by
      by_contra h0
      have hi0 : i.1 = 0 := by omega
      simp [hi0] at hx
    have hx_eq : x = l[i.1 - 1]'(by omega) := by
      rw [List.getLast?_take] at hx
      have hne_take : i.1 ≠ 0 := by omega
      rw [List.getElem?_eq_getElem (by omega)] at hx
      simp [hne_take] at hx
      exact hx.symm
    have hy_eq : y = l[j.1]'j.2 := by
      rw [List.head?_drop, List.getElem?_eq_getElem j.2] at hy
      exact (Option.some.inj hy).symm
    rw [hx_eq, hy_eq, ← heq]
    have hrel := List.isChain_iff_getElem.mp hch (i.1 - 1) (by omega)
    have hidx : i.1 - 1 + 1 = i.1 := by omega
    simpa [hidx] using hrel
  exact absurd (hmin l' hl'_ch hl'_hd hl'_last) (Nat.not_le.mpr hl'_len)

omit [Fintype N] in
private lemma aug_one_step (φ : α → ℕ) (hφ : ∀ e, φ e ≤ cap e) (u v : N) (a : α) (b : Bool)
    (hstep : (b = true ∧ tail a = u ∧ head a = v ∧ φ a < cap a) ∨
             (b = false ∧ head a = u ∧ tail a = v ∧ 0 < φ a)) :
    let φ' : α → ℕ := fun e => if e = a then (if b then φ a + 1 else φ a - 1) else φ e
    (∀ e, φ' e ≤ cap e) ∧
    (∀ e, e ≠ a → φ' e = φ e) ∧
    (∀ x, netOutflow tail head φ' x =
      netOutflow tail head φ x + (if u = x then 1 else 0) - (if v = x then 1 else 0)) := by
  intro φ'
  have hdiff : ∀ e : α, (φ' e : ℤ) - (φ e : ℤ) =
      if e = a then (if b then (1 : ℤ) else -1) else 0 := by
    intro e
    dsimp only [φ']
    split_ifs with he hb
    · subst he; omega
    · subst he
      rcases hstep with ⟨ht, _, _, _⟩ | ⟨_, _, _, hpos⟩
      · simp [hb] at ht
      · omega
    · simp
  refine ⟨?_, fun e he => by simp [φ', he], ?_⟩
  · intro e
    dsimp only [φ']
    split_ifs with he hb
    · subst he
      rcases hstep with ⟨_, _, _, hlt⟩ | ⟨hf, _, _, _⟩
      · omega
      · simp [hb] at hf
    · subst he
      have := hφ e
      omega
    · exact hφ e
  · intro x
    have hsum_tail :
        (∑ e ∈ univ.filter (fun e => tail e = x), (φ' e : ℤ)) -
          (∑ e ∈ univ.filter (fun e => tail e = x), (φ e : ℤ)) =
        if tail a = x then (if b then (1 : ℤ) else -1) else 0 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hdiff]
      rw [Finset.sum_filter]
      have hpoint : ∀ e : α,
          (if tail e = x then if e = a then if b then (1 : ℤ) else -1 else 0 else 0) =
          if e = a then (if tail a = x then if b then (1 : ℤ) else -1 else 0) else 0 := by
        intro e
        by_cases he : e = a
        · subst he; simp
        · simp [he]
      simp_rw [hpoint]
      simp
    have hsum_head :
        (∑ e ∈ univ.filter (fun e => head e = x), (φ' e : ℤ)) -
          (∑ e ∈ univ.filter (fun e => head e = x), (φ e : ℤ)) =
        if head a = x then (if b then (1 : ℤ) else -1) else 0 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hdiff]
      rw [Finset.sum_filter]
      have hpoint : ∀ e : α,
          (if head e = x then if e = a then if b then (1 : ℤ) else -1 else 0 else 0) =
          if e = a then (if head a = x then if b then (1 : ℤ) else -1 else 0) else 0 := by
        intro e
        by_cases he : e = a
        · subst he; simp
        · simp [he]
      simp_rw [hpoint]
      simp
    have hnet : netOutflow tail head φ' x - netOutflow tail head φ x =
        (if tail a = x then (if b then (1 : ℤ) else -1) else 0) -
        (if head a = x then (if b then (1 : ℤ) else -1) else 0) := by
      unfold netOutflow
      linarith [hsum_tail, hsum_head]
    rcases hstep with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
    · simp only [↓reduceIte] at hnet
      linarith
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnet
      by_cases h1 : tail a = x <;> by_cases h2 : head a = x <;> simp [h1, h2] at hnet ⊢ <;> omega

omit [Fintype N] in
private lemma exists_aug_of_nodup_chain (φ : α → ℕ) (hφ : ∀ e, φ e ≤ cap e) :
    ∀ (l : List N), l.Nodup → l.IsChain (resAdj tail head cap φ) →
      ∀ u v : N, l.head? = some u → l.getLast? = some v →
      ∃ φ' : α → ℕ, (∀ e, φ' e ≤ cap e) ∧
        (∀ e, (tail e ∉ l ∨ head e ∉ l) → φ' e = φ e) ∧
        (∀ x, netOutflow tail head φ' x =
          netOutflow tail head φ x + (if u = x then 1 else 0) - (if v = x then 1 else 0)) := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ _ hhd; simp at hhd
  | cons a tl ih =>
    intro hnd hch u v hhd hlast
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨φ, hφ, fun _ _ => rfl, fun x => by ring⟩
    | cons w rest =>
      rw [List.nodup_cons] at hnd
      rw [List.isChain_cons_cons] at hch
      have hlast_tl : (w :: rest).getLast? = some v := by
        simpa [List.getLast?_cons_cons] using hlast
      obtain ⟨φ₁, hφ₁_cap, hφ₁_eq, hφ₁_net⟩ := ih hnd.2 hch.2 w v rfl hlast_tl
      rcases hch.1 with ⟨e₀, ⟨ht, hh, hlt⟩ | ⟨hh, ht, hpos⟩⟩
      · have he₀_eq : φ₁ e₀ = φ e₀ := hφ₁_eq e₀ (Or.inl (ht ▸ hnd.1))
        obtain ⟨hcap', heq', hnet'⟩ := aug_one_step tail head cap φ₁ hφ₁_cap a w e₀ true
          (Or.inl ⟨rfl, ht, hh, he₀_eq.symm ▸ hlt⟩)
        refine ⟨_, hcap', fun e he => ?_, fun x => ?_⟩
        · have he_ne : e ≠ e₀ := by
            intro h; subst h
            rcases he with h1 | h2
            · exact h1 (ht ▸ List.mem_cons_self)
            · exact h2 (hh ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have he_tl : tail e ∉ w :: rest ∨ head e ∉ w :: rest := by
            rcases he with h1 | h2
            · exact Or.inl fun hm => h1 (List.mem_cons_of_mem _ hm)
            · exact Or.inr fun hm => h2 (List.mem_cons_of_mem _ hm)
          exact (heq' e he_ne).trans (hφ₁_eq e he_tl)
        · rw [hnet' x, hφ₁_net x]; ring
      · have he₀_eq : φ₁ e₀ = φ e₀ := hφ₁_eq e₀ (Or.inr (hh ▸ hnd.1))
        obtain ⟨hcap', heq', hnet'⟩ := aug_one_step tail head cap φ₁ hφ₁_cap a w e₀ false
          (Or.inr ⟨rfl, hh, ht, he₀_eq.symm ▸ hpos⟩)
        refine ⟨_, hcap', fun e he => ?_, fun x => ?_⟩
        · have he_ne : e ≠ e₀ := by
            intro h; subst h
            rcases he with h1 | h2
            · exact h1 (ht ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            · exact h2 (hh ▸ List.mem_cons_self)
          have he_tl : tail e ∉ w :: rest ∨ head e ∉ w :: rest := by
            rcases he with h1 | h2
            · exact Or.inl fun hm => h1 (List.mem_cons_of_mem _ hm)
            · exact Or.inr fun hm => h2 (List.mem_cons_of_mem _ hm)
          exact (heq' e he_ne).trans (hφ₁_eq e he_tl)
        · rw [hnet' x, hφ₁_net x]; ring

private theorem exists_maxFlow_minCut (hst : s ≠ t) :
    ∃ (φ : α → ℕ) (X : Finset N),
      IsSTFlow tail head cap s t φ ∧ s ∈ X ∧ t ∉ X ∧
      flowValue tail head s φ =
        ∑ a ∈ univ.filter (fun a => tail a ∈ X ∧ head a ∉ X), (cap a : ℤ) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ φ : α → ℕ, IsSTFlow tail head cap s t φ ∧ flowValue tail head s φ = (k : ℤ)
  let M : ℕ := ∑ a : α, cap a
  have hP0 : P 0 := by
    refine ⟨fun _ => 0, ⟨fun _ => Nat.zero_le _, fun _ _ _ => by simp⟩, by simp [flowValue]⟩
  let kmax : ℕ := Nat.findGreatest P M
  have hPkmax : P kmax := Nat.findGreatest_spec (Nat.zero_le M) hP0
  obtain ⟨φ, hφ, hφ_val⟩ := hPkmax
  let X : Finset N := univ.filter fun v => Relation.ReflTransGen (resAdj tail head cap φ) s v
  have hsX : s ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have htX : t ∉ X := by
    intro htmem
    have hreach : Relation.ReflTransGen (resAdj tail head cap φ) s t := (mem_filter.mp htmem).2
    obtain ⟨l, hnd, hch, hhd, hlast⟩ := exists_nodup_res_chain tail head cap φ hreach
    obtain ⟨φ', hφ'_cap, _, hφ'_net⟩ := exists_aug_of_nodup_chain tail head cap φ hφ.1 l hnd hch s t hhd hlast
    have hφ'_flow : IsSTFlow tail head cap s t φ' := by
      refine ⟨hφ'_cap, fun x hxs hxt => ?_⟩
      have hnet0 := hφ'_net x
      rw [netOutflow_eq_zero_of_isSTFlow tail head cap s t hφ hxs hxt] at hnet0
      simp only [hxs.symm, hxt.symm, ↓reduceIte, add_zero, sub_zero] at hnet0
      unfold netOutflow at hnet0
      have hz : (∑ a ∈ univ.filter (fun a => head a = x), (φ' a : ℤ)) =
          ∑ a ∈ univ.filter (fun a => tail a = x), (φ' a : ℤ) := by omega
      exact_mod_cast hz
    have hφ'_val : flowValue tail head s φ' = ((kmax + 1 : ℕ) : ℤ) := by
      have hns := hφ'_net s
      change flowValue tail head s φ' = flowValue tail head s φ +
        (if s = s then 1 else 0) - (if t = s then 1 else 0) at hns
      simp only [↓reduceIte, hst.symm] at hns
      omega
    have hleM : kmax + 1 ≤ M := by
      have h1 := flowValue_le_sum_cap tail head cap s t hφ'_flow
      rw [hφ'_val] at h1
      have hM : (M : ℤ) = ∑ a : α, (cap a : ℤ) := by simp [M]
      omega
    have hPk1 : P (kmax + 1) := ⟨φ', hφ'_flow, hφ'_val⟩
    have hge : kmax + 1 ≤ kmax := Nat.le_findGreatest hleM hPk1
    omega
  refine ⟨φ, X, hφ, hsX, htX, ?_⟩
  have hsum_lhs : ∑ x ∈ X, netOutflow tail head φ x = flowValue tail head s φ := by
    rw [Finset.sum_eq_single s]
    · rfl
    · intro x hx hxs
      have hxt : x ≠ t := fun h => htX (h ▸ hx)
      exact netOutflow_eq_zero_of_isSTFlow tail head cap s t hφ hxs hxt
    · intro hnot; exact absurd hsX hnot
  have hcut := sum_netOutflow_eq_cut tail head φ X
  rw [hsum_lhs] at hcut
  have hfwd : ∑ a ∈ univ.filter (fun a => tail a ∈ X ∧ head a ∉ X), (φ a : ℤ) =
      ∑ a ∈ univ.filter (fun a => tail a ∈ X ∧ head a ∉ X), (cap a : ℤ) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_filter] at ha
    have hle := hφ.1 a
    have hnotlt : ¬ φ a < cap a := by
      intro hlt
      have hreach_t : Relation.ReflTransGen (resAdj tail head cap φ) s (tail a) :=
        (Finset.mem_filter.mp ha.2.1).2
      have hreach_h : Relation.ReflTransGen (resAdj tail head cap φ) s (head a) :=
        hreach_t.tail ⟨a, Or.inl ⟨rfl, rfl, hlt⟩⟩
      exact ha.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_h⟩)
    exact_mod_cast (by omega : φ a = cap a)
  have hbwd : ∑ a ∈ univ.filter (fun a => tail a ∉ X ∧ head a ∈ X), (φ a : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_filter] at ha
    have hnotpos : ¬ 0 < φ a := by
      intro hpos
      have hreach_h : Relation.ReflTransGen (resAdj tail head cap φ) s (head a) :=
        (Finset.mem_filter.mp ha.2.2).2
      have hreach_t : Relation.ReflTransGen (resAdj tail head cap φ) s (tail a) :=
        hreach_h.tail ⟨a, Or.inr ⟨rfl, rfl, hpos⟩⟩
      exact ha.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_t⟩)
    exact_mod_cast (by omega : φ a = 0)
  rw [hcut, hfwd, hbwd, sub_zero]

end MaxFlowMinCut

section CutFlip

variable {V : Type*} [Fintype V] [DecidableEq V]

private def crossCount (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  #(univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∈ B)

private lemma crossCount_comm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossCount G A B = crossCount G B A := by
  unfold crossCount
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩
  · intro p₁ _ p₂ _ h
    exact Prod.swap_injective h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨q.swap, ?_, Prod.swap_swap q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
    exact ⟨hq.1.symm, hq.2.2, hq.2.1⟩

private lemma crossCount_union_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {A₁ A₂ B : Finset V} (hdisj : Disjoint A₁ A₂) :
    crossCount G (A₁ ∪ A₂) B = crossCount G A₁ B + crossCount G A₂ B := by
  unfold crossCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  · refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Finset.disjoint_left.mp hdisj h1.2.1 h2.2.1

private lemma crossCount_union_right (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B₁ B₂ : Finset V} (hdisj : Disjoint B₁ B₂) :
    crossCount G A (B₁ ∪ B₂) = crossCount G A B₁ + crossCount G A B₂ := by
  rw [crossCount_comm, crossCount_union_left G hdisj, crossCount_comm G B₁ A, crossCount_comm G B₂ A]

private lemma cutSize_eq_crossCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutSize G S = crossCount G S Sᶜ := by
  unfold cutSize crossCount
  congr 1; ext p; simp

private lemma cutSize_sub_symmDiff (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) :
    (cutSize G S : ℤ) - (cutSize G (symmDiff S U) : ℤ) =
      ((crossCount G (S ∩ U) (Sᶜ \ U) : ℤ) + (crossCount G (Sᶜ ∩ U) (S \ U) : ℤ)) -
      ((crossCount G (S ∩ U) (S \ U) : ℤ) + (crossCount G (Sᶜ ∩ U) (Sᶜ \ U) : ℤ)) := by
  rw [cutSize_eq_crossCount, cutSize_eq_crossCount]
  have hS : S = (S ∩ U) ∪ (S \ U) := by ext v; simp; tauto
  have hSc : Sᶜ = (Sᶜ ∩ U) ∪ (Sᶜ \ U) := by ext v; simp; tauto
  have hSU : symmDiff S U = (S \ U) ∪ (Sᶜ ∩ U) := by
    ext v; simp [Finset.mem_symmDiff]; tauto
  have hSUc : (symmDiff S U)ᶜ = (S ∩ U) ∪ (Sᶜ \ U) := by
    ext v; simp; tauto
  have hd1 : Disjoint (S ∩ U) (S \ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd2 : Disjoint (Sᶜ ∩ U) (Sᶜ \ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd3 : Disjoint (S \ U) (Sᶜ ∩ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd4 : Disjoint (S ∩ U) (Sᶜ \ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have h1 : crossCount G S Sᶜ =
      crossCount G (S ∩ U) (Sᶜ ∩ U) + crossCount G (S ∩ U) (Sᶜ \ U) +
      crossCount G (S \ U) (Sᶜ ∩ U) + crossCount G (S \ U) (Sᶜ \ U) := by
    conv_lhs => rw [hSc]
    conv_lhs => arg 2; rw [hS]
    rw [crossCount_union_left G hd1, crossCount_union_right G hd2, crossCount_union_right G hd2]
    omega
  have h2 : crossCount G (symmDiff S U) (symmDiff S U)ᶜ =
      crossCount G (S \ U) (S ∩ U) + crossCount G (S \ U) (Sᶜ \ U) +
      crossCount G (Sᶜ ∩ U) (S ∩ U) + crossCount G (Sᶜ ∩ U) (Sᶜ \ U) := by
    conv_lhs => rw [hSUc]
    conv_lhs => arg 2; rw [hSU]
    rw [crossCount_union_left G hd3, crossCount_union_right G hd4,
      crossCount_union_right G hd4]
    omega
  have hc1 := crossCount_comm G (S \ U) (Sᶜ ∩ U)
  have hc2 := crossCount_comm G (S \ U) (S ∩ U)
  have hc3 := crossCount_comm G (Sᶜ ∩ U) (S ∩ U)
  omega

end CutFlip

end OneTwoThreePortLem4

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (hS : IsMaxCut G S) (σ : Finset (V × V))
    (hσ : IsSideOrientation G S σ) :
    ∃ φ : AuxArc G S σ → ℕ,
      IsSTFlow (auxTail G S σ) (auxHead G S σ) (fun _ => 1) Node.src Node.snk φ ∧
      flowValue (auxTail G S σ) (auxHead G S σ) Node.src φ = (#σ : ℤ) := by
  classical
  let _instNode : Fintype (Node V) :=
    Fintype.ofEquiv (V ⊕ Bool)
      { toFun := fun | Sum.inl v => Node.vert v | Sum.inr false => Node.src | Sum.inr true => Node.snk
        invFun := fun | Node.vert v => Sum.inl v | Node.src => Sum.inr false | Node.snk => Sum.inr true
        left_inv := fun | Sum.inl _ => rfl | Sum.inr false => rfl | Sum.inr true => rfl
        right_inv := fun | Node.vert _ => rfl | Node.src => rfl | Node.snk => rfl }
  have hst : (Node.src : Node V) ≠ Node.snk := fun h => by cases h
  obtain ⟨φ, X, hφ, hsrcX, hsnkX, hval_eq⟩ :=
    OneTwoThreePortLem4.exists_maxFlow_minCut (auxTail G S σ) (auxHead G S σ) (fun _ => 1)
      Node.src Node.snk hst
  refine ⟨φ, hφ, ?_⟩
  -- Upper bound: flowValue ≤ #σ
  have hle : flowValue (auxTail G S σ) (auxHead G S σ) Node.src φ ≤ (#σ : ℤ) := by
    unfold flowValue
    have hno_in : (univ.filter fun a : AuxArc G S σ => auxHead G S σ a = Node.src) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rcases a with d | p | p <;> simp [auxHead]
    have hsrc_sum : ∑ a ∈ univ.filter (fun a : AuxArc G S σ => auxTail G S σ a = Node.src), (φ a : ℤ) ≤
        (#(univ.filter fun a : AuxArc G S σ => auxTail G S σ a = Node.src) : ℤ) := by
      calc
        ∑ a ∈ univ.filter (fun a : AuxArc G S σ => auxTail G S σ a = Node.src), (φ a : ℤ)
          ≤ ∑ _a ∈ univ.filter (fun a : AuxArc G S σ => auxTail G S σ a = Node.src), (1 : ℤ) :=
              Finset.sum_le_sum fun a _ => by exact_mod_cast hφ.1 a
        _ = _ := by simp
    have hsrc_card : (#(univ.filter fun a : AuxArc G S σ => auxTail G S σ a = Node.src) : ℤ) = (#σ : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      change (∑ a : {d : V × V // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)} ⊕ (↥σ ⊕ ↥σ),
        if auxTail G S σ a = Node.src then (1 : ℤ) else 0) = (#σ : ℤ)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [auxTail]
    rw [hno_in, Finset.sum_empty, sub_zero]
    omega
  -- Lower bound: #σ ≤ cut capacity of X = flowValue
  let U : Finset V := univ.filter fun v => Node.vert v ∈ X
  have hU : ∀ v : V, v ∈ U ↔ Node.vert v ∈ X := fun v => by simp [U]
  have hcut_cap :
      ∑ a ∈ univ.filter (fun a : AuxArc G S σ => auxTail G S σ a ∈ X ∧ auxHead G S σ a ∉ X), (1 : ℤ) =
        (OneTwoThreePortLem4.crossCount G (S ∩ U) (Sᶜ \ U) : ℤ) +
        (OneTwoThreePortLem4.crossCount G (Sᶜ ∩ U) (S \ U) : ℤ) +
        (∑ p ∈ σ, ((if p.1 ∉ U then (1 : ℤ) else 0) + (if p.2 ∈ U then 1 else 0))) := by
    rw [Finset.sum_const, nsmul_one]
    -- Split AuxArc = Cross ⊕ σ ⊕ σ via Fintype.sum_sum_type
    have hcard_eq :
        (#(univ.filter fun a : AuxArc G S σ => auxTail G S σ a ∈ X ∧ auxHead G S σ a ∉ X) : ℤ) =
        ∑ a : AuxArc G S σ, if auxTail G S σ a ∈ X ∧ auxHead G S σ a ∉ X then (1 : ℤ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hcard_eq]
    change (∑ a : {d : V × V // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)} ⊕ (↥σ ⊕ ↥σ),
      if auxTail G S σ a ∈ X ∧ auxHead G S σ a ∉ X then (1 : ℤ) else 0) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hsrc_part :
        (∑ p : ↥σ, if auxTail G S σ (Sum.inr (Sum.inl p)) ∈ X ∧
            auxHead G S σ (Sum.inr (Sum.inl p)) ∉ X then (1 : ℤ) else 0) =
        ∑ p ∈ σ, if p.1 ∉ U then (1 : ℤ) else 0 := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach σ (fun p => if p.1 ∉ U then (1 : ℤ) else 0)]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [auxTail, auxHead, hsrcX, hU]
    have hsnk_part :
        (∑ p : ↥σ, if auxTail G S σ (Sum.inr (Sum.inr p)) ∈ X ∧
            auxHead G S σ (Sum.inr (Sum.inr p)) ∉ X then (1 : ℤ) else 0) =
        ∑ p ∈ σ, if p.2 ∈ U then (1 : ℤ) else 0 := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach σ (fun p => if p.2 ∈ U then (1 : ℤ) else 0)]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [auxTail, auxHead, hsnkX, hU]
    have hmid_part :
        (∑ d : {d : V × V // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)},
          if auxTail G S σ (Sum.inl d) ∈ X ∧ auxHead G S σ (Sum.inl d) ∉ X then (1 : ℤ) else 0) =
        (OneTwoThreePortLem4.crossCount G (S ∩ U) (Sᶜ \ U) : ℤ) +
        (OneTwoThreePortLem4.crossCount G (Sᶜ ∩ U) (S \ U) : ℤ) := by
      have hcast :
          (∑ d : {d : V × V // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)},
            if auxTail G S σ (Sum.inl d) ∈ X ∧ auxHead G S σ (Sum.inl d) ∉ X then (1 : ℤ) else 0) =
          (#(univ.filter fun p : V × V =>
            (G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S)) ∧ p.1 ∈ U ∧ p.2 ∉ U) : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
        congr 1
        refine Finset.card_bij (fun d _ => d.1) ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, auxTail, auxHead, ← hU] at hd ⊢
          exact ⟨d.2, hd⟩
        · intro d₁ _ d₂ _ h; exact Subtype.ext h
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨⟨p, hp.1⟩, by simp [auxTail, auxHead, ← hU, hp.2], rfl⟩
      rw [hcast]
      unfold OneTwoThreePortLem4.crossCount
      norm_cast
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
          Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl]
        tauto
      · refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_compl] at h1 h2
        exact h2.2.1.1 h1.2.1.1
    rw [hmid_part, hsrc_part, hsnk_part, Finset.sum_add_distrib]
  have hdiff := OneTwoThreePortLem4.cutSize_sub_symmDiff G S U
  have hmax_le : (cutSize G (symmDiff S U) : ℤ) ≤ (cutSize G S : ℤ) := by exact_mod_cast hS (symmDiff S U)
  have hcross_le :
      (#(σ.filter fun p : V × V => p.1 ∈ U ∧ p.2 ∉ U) : ℤ) ≤
        (OneTwoThreePortLem4.crossCount G (S ∩ U) (S \ U) : ℤ) +
        (OneTwoThreePortLem4.crossCount G (Sᶜ ∩ U) (Sᶜ \ U) : ℤ) := by
    unfold OneTwoThreePortLem4.crossCount
    norm_cast
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hpG := hσ.1 p hp.1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl]
      by_cases h1 : p.1 ∈ S
      · exact Or.inl ⟨hpG.1, ⟨h1, hp.2.1⟩, ⟨hpG.2.mp h1, hp.2.2⟩⟩
      · exact Or.inr ⟨hpG.1, ⟨h1, hp.2.1⟩, ⟨fun h2 => h1 (hpG.2.mpr h2), hp.2.2⟩⟩
    · refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        Finset.mem_compl] at h1 h2
      exact h2.2.1.1 h1.2.1.1
  have hsum_le :
      (#σ : ℤ) - (#(σ.filter fun p : V × V => p.1 ∈ U ∧ p.2 ∉ U) : ℤ) ≤
        ∑ p ∈ σ, ((if p.1 ∉ U then (1 : ℤ) else 0) + (if p.2 ∈ U then 1 else 0)) := by
    calc
      (#σ : ℤ) - (#(σ.filter fun p : V × V => p.1 ∈ U ∧ p.2 ∉ U) : ℤ)
        = ∑ p ∈ σ, ((1 : ℤ) - if p.1 ∈ U ∧ p.2 ∉ U then 1 else 0) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, Finset.card_filter,
              Nat.cast_sum]
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      _ ≤ ∑ p ∈ σ, ((if p.1 ∉ U then (1 : ℤ) else 0) + (if p.2 ∈ U then 1 else 0)) :=
            Finset.sum_le_sum fun p _ => by
              by_cases h1 : p.1 ∈ U <;> by_cases h2 : p.2 ∈ U <;> simp [h1, h2]
  have hge : (#σ : ℤ) ≤ flowValue (auxTail G S σ) (auxHead G S σ) Node.src φ := by
    rw [hval_eq]
    have hval_cap :
        (∑ a ∈ univ.filter (fun a : AuxArc G S σ => auxTail G S σ a ∈ X ∧ auxHead G S σ a ∉ X),
          ((fun _ => (1 : ℕ)) a : ℤ)) =
        ∑ a ∈ univ.filter (fun a : AuxArc G S σ => auxTail G S σ a ∈ X ∧ auxHead G S σ a ∉ X),
          (1 : ℤ) := by simp
    rw [hval_cap, hcut_cap]
    linarith [hdiff, hmax_le, hcross_le, hsum_le]
  omega
