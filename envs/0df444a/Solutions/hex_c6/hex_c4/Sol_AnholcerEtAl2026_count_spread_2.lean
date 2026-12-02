-- Prove2me | solution 2 for AnholcerEtAl2026.count_spread
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T17:56:19.372525+00:00
-- url     : https://prove2.me/submissions/eb8b9696-4219-484b-b387-47ad47118fd1

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Theorems.hex_6d.hex_ed.Thm_AnholcerEtAl2026_universal_iff_exact
import Mathlib

namespace AnholcerEtAl2026
open Finset

private lemma lastTurns_one_eq_singleton' {n : ℕ} (w : List (Fin n)) (j : Fin n)
    (hX : (turnsOf w j).Nonempty) :
    lastTurns w 1 j = {(turnsOf w j).max' hX} := by
  ext t
  simp only [lastTurns, mem_filter, mem_singleton]
  constructor
  · rintro ⟨ht, hcard⟩
    have hemp : (turnsOf w j).filter (fun s => t < s) = ∅ := by
      rw [← card_eq_zero]; omega
    apply le_antisymm
    · exact le_max' _ _ ht
    · by_contra hlt
      push Not at hlt
      have hmem : (turnsOf w j).max' hX ∈ (turnsOf w j).filter (fun s => t < s) :=
        mem_filter.mpr ⟨max'_mem _ _, hlt⟩
      rw [hemp] at hmem
      exact notMem_empty _ hmem
  · rintro rfl
    refine ⟨max'_mem _ _, ?_⟩
    have hemp : (turnsOf w j).filter (fun s => (turnsOf w j).max' hX < s) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro s hs
      exact not_lt_of_ge (le_max' _ _ (mem_filter.mp hs).1) (mem_filter.mp hs).2
    rw [hemp, card_empty]; omega

private lemma list_count_eq_turnsOf_card {n : ℕ} (w : List (Fin n)) (a : Fin n) :
    w.count a = (turnsOf w a).card := by
  unfold turnsOf
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, ih]
    let S := univ.filter (fun t : Fin (x :: xs).length => (x :: xs).get t = a)
    let S0 := S.filter (fun t => t = 0)
    let S1 := S.filter (fun t => t ≠ 0)
    have hpart : S.card = S0.card + S1.card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext t; simp only [S0, S1, mem_union, mem_filter]
        by_cases h : t = 0 <;> simp [h]
      · rw [disjoint_left]; intro t ht0 ht1
        exact (mem_filter.mp ht1).2 (mem_filter.mp ht0).2
    have hS0 : S0.card = if x = a then 1 else 0 := by
      by_cases hxa : x = a
      · have h : S0 = {0} := by
          ext t; simp only [S0, S, mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro rfl; exact ⟨by simpa using hxa, rfl⟩
        rw [h, card_singleton, if_pos hxa]
      · have h : S0 = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro t ht
          have ⟨h1, h2⟩ := mem_filter.mp ht
          subst h2
          exact hxa (by simpa using (mem_filter.mp h1).2)
        rw [h, card_empty, if_neg hxa]
    have hS1 : S1.card = (univ.filter fun t : Fin xs.length => xs.get t = a).card := by
      refine card_bij (fun (t : Fin (x :: xs).length) (ht : t ∈ S1) =>
          t.pred (mem_filter.mp ht).2) ?_ ?_ ?_
      · intro t ht
        have ht1 := (mem_filter.mp (mem_filter.mp ht).1).2
        have ht0 := (mem_filter.mp ht).2
        simp only [mem_filter, mem_univ, true_and]
        have hget : (x :: xs).get t = xs.get (t.pred ht0) := by
          cases t using Fin.cases with
          | zero => exact absurd rfl ht0
          | succ k => simp
        rwa [← hget]
      · intro t₁ ht₁ t₂ ht₂ heq
        have := congrArg Fin.succ heq
        simpa [Fin.succ_pred] using this
      · intro k hk
        refine ⟨k.succ, ?_, by simp⟩
        simp only [S1, S, mem_filter, mem_univ, true_and]
        exact ⟨by simpa using (mem_filter.mp hk).2, Fin.succ_ne_zero k⟩
    show (univ.filter fun t : Fin xs.length => xs.get t = a).card + (if (x == a) then 1 else 0) = S.card
    rw [hpart, hS0, hS1]
    simp only [beq_iff_eq]
    by_cases hxa : x = a <;> simp [hxa, add_comm]

private lemma two_mul_sum_card_filter_le {α : Type*} [LinearOrder α] (S : Finset α) :
    2 * ∑ t ∈ S, (S.filter (· ≤ t)).card = S.card * (S.card + 1) := by
  have hlt : ∑ t ∈ S, (S.filter (· < t)).card + S.card = ∑ t ∈ S, (S.filter (· ≤ t)).card := by
    have h1 : ∀ t ∈ S, (S.filter (· < t)).card + 1 = (S.filter (· ≤ t)).card := by
      intro t ht
      have hins : S.filter (· ≤ t) = insert t (S.filter (· < t)) := by
        ext s; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hs, hle⟩
          rcases lt_or_eq_of_le hle with h | rfl
          · exact Or.inr ⟨hs, h⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hs, hlt⟩)
          · exact ⟨ht, le_rfl⟩
          · exact ⟨hs, le_of_lt hlt⟩
      have hnot : t ∉ S.filter (· < t) := by simp
      rw [hins, card_insert_of_notMem hnot]
    calc (∑ t ∈ S, (S.filter (· < t)).card) + S.card
        = ∑ t ∈ S, ((S.filter (· < t)).card + 1) := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ = ∑ t ∈ S, (S.filter (· ≤ t)).card := sum_congr rfl h1
  have hswap : ∑ t ∈ S, (S.filter (· < t)).card = ∑ s ∈ S, (S.filter (s < ·)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
  have htot : ∑ t ∈ S, (S.filter (· ≤ t)).card + ∑ t ∈ S, (S.filter (t < ·)).card = S.card * S.card := by
    rw [← sum_add_distrib]
    have hper : ∀ t ∈ S, (S.filter (· ≤ t)).card + (S.filter (t < ·)).card = S.card := by
      intro t _
      rw [← card_union_of_disjoint]
      · congr 1; ext s; simp only [mem_union, mem_filter]
        exact ⟨fun h => by rcases h with ⟨hs, _⟩ | ⟨hs, _⟩ <;> exact hs,
          fun hs => by rcases le_or_gt s t with h | h <;> [exact Or.inl ⟨hs, h⟩; exact Or.inr ⟨hs, h⟩]⟩
      · rw [disjoint_left]; intro s h1 h2
        exact not_lt_of_ge (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [sum_congr rfl hper, sum_const, smul_eq_mul]
  have hmul : S.card * (S.card + 1) = S.card * S.card + S.card := by ring
  omega

end AnholcerEtAl2026

theorem solution {n : ℕ} (hn : 3 ≤ n) (w : List (Fin n)) (hw : AnholcerEtAl2026.Universal ⊤ w)
    (hne : ∀ a, 0 < w.count a) (a b : Fin n) (ha : ∀ x, w.count a ≤ w.count x) :
    w.count b ≤ w.count a + (w.count a + n - 3) / (n - 2) := by
  open AnholcerEtAl2026 Finset in
  have hba_pos : 1 ≤ w.count a := hne a
  by_cases hsmall : w.count b ≤ w.count a + 1
  · have hdiv_ge1 : 1 ≤ (w.count a + n - 3) / (n - 2) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    omega
  -- Main case: w.count b ≥ w.count a + 2
  have hab : a ≠ b := by intro h; subst h; omega
  set ba : ℕ := w.count a
  set d : ℕ := w.count b - ba - 1
  have hd_pos : 1 ≤ d := by omega
  have hbb_eq : w.count b = ba + d + 1 := by omega
  have hXb : (turnsOf w b).Nonempty := by
    rw [← card_pos, ← list_count_eq_turnsOf_card]; omega
  let mb := (turnsOf w b).max' hXb
  let Xa := turnsOf w a
  let Xb' := (turnsOf w b).erase mb
  let X3 := univ.filter fun t : Fin w.length => w.get t ≠ a ∧ w.get t ≠ b
  have hXa_card : Xa.card = ba := (list_count_eq_turnsOf_card w a).symm
  have hXb'_card : Xb'.card = ba + d := by
    rw [card_erase_of_mem (max'_mem _ _), ← list_count_eq_turnsOf_card]; omega
  -- Exact characterization of eps w 1 a b
  have heps : ∀ t : Fin w.length,
      eps w 1 a b t = if t ∈ Xa then -1 else if t ∈ Xb' then 1 else 0 := by
    intro t
    unfold eps
    rw [lastTurns_one_eq_singleton' w b hXb]
    have hmem_a : w.get t = a ↔ t ∈ Xa := by simp [Xa, turnsOf]
    have hmem_b' : (t ∈ turnsOf w b ∧ t ∉ ({mb} : Finset (Fin w.length))) ↔ t ∈ Xb' := by
      simp [Xb', mem_erase, and_comm]
    by_cases h1 : w.get t = a
    · rw [if_pos h1, if_pos (hmem_a.mp h1)]
    · rw [if_neg h1, if_neg (mt hmem_a.mpr h1)]
      by_cases h2 : t ∈ turnsOf w b ∧ t ∉ ({mb} : Finset (Fin w.length))
      · rw [if_pos h2, if_pos (hmem_b'.mp h2)]
      · rw [if_neg h2, if_neg (mt hmem_b'.mpr h2)]
  -- Disjointness of Xa and Xb'
  have hdisj_ab : Disjoint Xa Xb' := by
    rw [disjoint_left]; intro t ht1 ht2
    have h1 : w.get t = a := (mem_filter.mp ht1).2
    have h2 : w.get t = b := (mem_filter.mp (mem_of_mem_erase ht2)).2
    exact hab (h1.symm.trans h2)
  -- Express walk w 1 a b (y + 1) as difference of prefix counts
  have hwalk_eq : ∀ t : Fin w.length,
      walk w 1 a b ((t : ℕ) + 1) =
        ((Xb'.filter (· ≤ t)).card : ℤ) - ((Xa.filter (· ≤ t)).card : ℤ) := by
    intro t
    unfold walk
    have hfilt : univ.filter (fun s : Fin w.length => (s : ℕ) < (t : ℕ) + 1) =
        univ.filter (fun s : Fin w.length => s ≤ t) := by
      ext s; simp only [mem_filter, mem_univ, true_and, Fin.le_def]; omega
    rw [hfilt]
    simp_rw [heps]
    have hsplit : ∀ s : Fin w.length,
        (if s ∈ Xa then (-1 : ℤ) else if s ∈ Xb' then 1 else 0) =
        (if s ∈ Xb' then (1 : ℤ) else 0) - (if s ∈ Xa then (1 : ℤ) else 0) := by
      intro s
      by_cases hsa : s ∈ Xa
      · have hsb : s ∉ Xb' := disjoint_left.mp hdisj_ab hsa
        simp [hsa, hsb]
      · by_cases hsb : s ∈ Xb' <;> simp [hsa, hsb]
    simp_rw [hsplit]
    rw [sum_sub_distrib]
    congr 1
    · rw [sum_boole, filter_filter]
      congr 2; ext s; simp [and_comm]
    · rw [sum_boole, filter_filter]
      congr 2; ext s; simp [and_comm]
  -- Walk at the end equals d
  have hwalk_end : walk w 1 a b w.length = (d : ℤ) := by
    unfold walk
    have hall : univ.filter (fun s : Fin w.length => (s : ℕ) < w.length) = univ := by
      ext s; simp
    rw [hall]
    simp_rw [heps]
    have hsplit : ∀ s : Fin w.length,
        (if s ∈ Xa then (-1 : ℤ) else if s ∈ Xb' then 1 else 0) =
        (if s ∈ Xb' then (1 : ℤ) else 0) - (if s ∈ Xa then (1 : ℤ) else 0) := by
      intro s
      by_cases hsa : s ∈ Xa
      · have hsb : s ∉ Xb' := disjoint_left.mp hdisj_ab hsa
        simp [hsa, hsb]
      · by_cases hsb : s ∈ Xb' <;> simp [hsa, hsb]
    simp_rw [hsplit]
    rw [sum_sub_distrib, sum_boole, sum_boole]
    have h1 : (univ.filter fun s => s ∈ Xb') = Xb' := by ext s; simp
    have h2 : (univ.filter fun s => s ∈ Xa) = Xa := by ext s; simp
    rw [h1, h2, hXb'_card, hXa_card]
    omega
  -- Summation by parts: ∑ t, walk w 1 a b (t + 1) = F w b - cval w mb - F w a
  have hsum_walk : ∑ t : Fin w.length, walk w 1 a b ((t : ℕ) + 1) =
      (F w b : ℤ) - (cval w mb : ℤ) - (F w a : ℤ) := by
    have h1 : ∑ t : Fin w.length, walk w 1 a b ((t : ℕ) + 1) =
        ∑ t : Fin w.length, ∑ s : Fin w.length, if s ≤ t then eps w 1 a b s else 0 := by
      refine sum_congr rfl fun t _ => ?_
      unfold walk
      rw [← sum_filter]
      congr 1; ext s; simp only [mem_filter, mem_univ, true_and, Fin.le_def]; omega
    rw [h1, sum_comm]
    have h2 : ∀ s : Fin w.length,
        (∑ t : Fin w.length, if s ≤ t then eps w 1 a b s else 0) =
        (cval w s : ℤ) * eps w 1 a b s := by
      intro s
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (univ.filter fun t : Fin w.length => s ≤ t).card = cval w s := by
        unfold cval
        rw [← card_range (w.length - (s : ℕ))]
        refine card_bij (fun (t : Fin w.length) _ => (t : ℕ) - (s : ℕ)) ?_ ?_ ?_
        · intro t ht
          have hle : (s : ℕ) ≤ (t : ℕ) := (mem_filter.mp ht).2
          exact mem_range.mpr (by omega)
        · intro t₁ ht₁ t₂ ht₂ heq
          have h1 : (s : ℕ) ≤ (t₁ : ℕ) := (mem_filter.mp ht₁).2
          have h2 : (s : ℕ) ≤ (t₂ : ℕ) := (mem_filter.mp ht₂).2
          ext; omega
        · intro k hk
          have hkl : k < w.length - (s : ℕ) := mem_range.mp hk
          refine ⟨⟨(s : ℕ) + k, by omega⟩, ?_, by simp⟩
          simp only [mem_filter, mem_univ, true_and, Fin.le_def]; omega
      rw [hcard]
    simp_rw [h2, heps]
    have hsplit : ∀ s : Fin w.length,
        (cval w s : ℤ) * (if s ∈ Xa then (-1 : ℤ) else if s ∈ Xb' then 1 else 0) =
        (if s ∈ Xb' then (cval w s : ℤ) else 0) - (if s ∈ Xa then (cval w s : ℤ) else 0) := by
      intro s
      by_cases hsa : s ∈ Xa
      · have hsb : s ∉ Xb' := disjoint_left.mp hdisj_ab hsa
        simp [hsa, hsb]
      · by_cases hsb : s ∈ Xb' <;> simp [hsa, hsb]
    simp_rw [hsplit]
    rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
    have hfx : (univ.filter fun s => s ∈ Xb') = Xb' := by ext s; simp
    have hfa : (univ.filter fun s => s ∈ Xa) = Xa := by ext s; simp
    rw [hfx, hfa]
    have hFb : (F w b : ℤ) = (cval w mb : ℤ) + ∑ s ∈ Xb', (cval w s : ℤ) := by
      unfold F
      rw [← add_sum_erase (turnsOf w b) (cval w) (max'_mem _ _)]
      push_cast; rfl
    have hFa : (F w a : ℤ) = ∑ s ∈ Xa, (cval w s : ℤ) := by
      unfold F; push_cast; rfl
    linarith
  -- Lower bound on Lam w 1 a b using walk_end
  have hLam_ge : (X3.card : ℤ) * (d : ℤ) - ∑ g ∈ X3, walk w 1 a b ((g : ℕ) + 1) ≤ Lam w 1 a b := by
    unfold Lam
    have hper : ∀ g ∈ X3, (d : ℤ) - walk w 1 a b ((g : ℕ) + 1) ≤ liftGain w 1 a b g := by
      intro g _
      unfold liftGain
      have hm_mem : w.length ∈ Icc ((g : ℕ) + 1) w.length := mem_Icc.mpr ⟨g.isLt, le_rfl⟩
      have hle := le_sup' (walk w 1 a b) hm_mem
      rw [hwalk_end] at hle
      linarith
    have hsum := sum_le_sum hper
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
    exact hsum
  -- Universal condition on arc a → b
  have huniv_ab : (F w b : ℤ) - (F w a : ℤ) + Lam w 1 a b ≤ (cval w mb : ℤ) :=
    (universal_iff_exact ⊤ w).mp hw a b hab hXb
  -- Partition Fin w.length into X3, Xa, Xb', {mb}
  have hpart_sum : ∑ t : Fin w.length, walk w 1 a b ((t : ℕ) + 1) =
      (∑ t ∈ X3, walk w 1 a b ((t : ℕ) + 1)) +
      (∑ t ∈ Xa, walk w 1 a b ((t : ℕ) + 1)) +
      (∑ t ∈ Xb', walk w 1 a b ((t : ℕ) + 1)) +
      walk w 1 a b ((mb : ℕ) + 1) := by
    have hU : (univ : Finset (Fin w.length)) = X3 ∪ Xa ∪ Xb' ∪ {mb} := by
      ext t
      simp only [mem_univ, mem_union, mem_singleton, X3, Xa, Xb', turnsOf, mem_filter, mem_erase,
        true_and, true_iff]
      by_cases h1 : w.get t = a
      · exact Or.inl (Or.inl (Or.inr h1))
      · by_cases h2 : w.get t = b
        · by_cases h3 : t = mb
          · exact Or.inr h3
          · exact Or.inl (Or.inr ⟨h3, h2⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨h1, h2⟩))
    have hd1 : Disjoint X3 Xa := by
      rw [disjoint_left]; intro t h1 h2
      exact (mem_filter.mp h1).2.1 (mem_filter.mp h2).2
    have hd2 : Disjoint (X3 ∪ Xa) Xb' := by
      rw [disjoint_union_left]
      refine ⟨?_, hdisj_ab⟩
      rw [disjoint_left]; intro t h1 h2
      exact (mem_filter.mp h1).2.2 (mem_filter.mp (mem_of_mem_erase h2)).2
    have hd3 : Disjoint (X3 ∪ Xa ∪ Xb') {mb} := by
      rw [disjoint_singleton_right]
      simp only [mem_union, X3, Xa, Xb', turnsOf, mem_filter, mem_erase, mem_univ, true_and, not_or]
      have hmb_b : w.get mb = b := (mem_filter.mp (max'_mem (turnsOf w b) hXb)).2
      exact ⟨⟨fun h => h.2 hmb_b, fun h => hab (h.symm.trans hmb_b)⟩, fun h => h.1 rfl⟩
    conv_lhs => rw [hU]
    rw [sum_union hd3, sum_union hd2, sum_union hd1, sum_singleton]
  -- Combined inequality after cancelling X3 sum
  have hmain : (X3.card : ℤ) * (d : ℤ) +
      (∑ t ∈ Xa, walk w 1 a b ((t : ℕ) + 1)) +
      (∑ t ∈ Xb', walk w 1 a b ((t : ℕ) + 1)) +
      walk w 1 a b ((mb : ℕ) + 1) ≤ 0 := by
    linarith
  -- Lower bound on X3.card: at least (n - 2) * ba
  have hX3_card : (n - 2) * ba ≤ X3.card := by
    have hfiber : X3.card = ∑ x ∈ univ.filter (fun x : Fin n => x ≠ a ∧ x ≠ b), w.count x := by
      have hf := card_eq_sum_card_fiberwise (s := X3)
        (t := univ.filter (fun x : Fin n => x ≠ a ∧ x ≠ b))
        (f := fun t : Fin w.length => w.get t)
        (fun t ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩)
      rw [hf]
      refine sum_congr rfl fun x hx => ?_
      rw [list_count_eq_turnsOf_card]
      congr 1; ext t
      have hx' := (mem_filter.mp hx).2
      simp only [X3, turnsOf, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨⟨by rw [h]; exact hx'.1, by rw [h]; exact hx'.2⟩, h⟩⟩
    rw [hfiber]
    have hfilt : (univ.filter fun x : Fin n => x ≠ a ∧ x ≠ b) = (univ.erase a).erase b := by
      ext x; simp [and_comm]
    have hcard_other : (univ.filter fun x : Fin n => x ≠ a ∧ x ≠ b).card = n - 2 := by
      rw [hfilt, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
      omega
    calc (n - 2) * ba = ∑ _x ∈ univ.filter (fun x : Fin n => x ≠ a ∧ x ≠ b), ba := by
          rw [sum_const, hcard_other, smul_eq_mul]
      _ ≤ ∑ x ∈ univ.filter (fun x : Fin n => x ≠ a ∧ x ≠ b), w.count x :=
          sum_le_sum fun x _ => ha x
  -- Lower bound on Xa sum
  have hXa_sum : -((ba * (ba + 1) : ℕ) : ℤ) ≤ 2 * ∑ t ∈ Xa, walk w 1 a b ((t : ℕ) + 1) := by
    have h1 : -(∑ t ∈ Xa, ((Xa.filter (· ≤ t)).card : ℤ)) ≤ ∑ t ∈ Xa, walk w 1 a b ((t : ℕ) + 1) := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun t _ => ?_
      rw [hwalk_eq t]
      have : (0 : ℤ) ≤ ((Xb'.filter (· ≤ t)).card : ℤ) := Nat.cast_nonneg _
      linarith
    have h2 := two_mul_sum_card_filter_le Xa
    rw [hXa_card] at h2
    have h2z : 2 * ∑ t ∈ Xa, ((Xa.filter (· ≤ t)).card : ℤ) = ((ba * (ba + 1) : ℕ) : ℤ) := by
      exact_mod_cast h2
    linarith
  -- Lower bound on Xb' sum
  have hXb'_sum : (((ba + d) * (ba + d + 1) : ℕ) : ℤ) - 2 * (ba : ℤ) * ((ba + d : ℕ) : ℤ) ≤
      2 * ∑ t ∈ Xb', walk w 1 a b ((t : ℕ) + 1) := by
    have h1 : (∑ t ∈ Xb', ((Xb'.filter (· ≤ t)).card : ℤ)) - (ba : ℤ) * (Xb'.card : ℤ) ≤
        ∑ t ∈ Xb', walk w 1 a b ((t : ℕ) + 1) := by
      have hsub : (∑ t ∈ Xb', ((Xb'.filter (· ≤ t)).card : ℤ)) - (ba : ℤ) * (Xb'.card : ℤ) =
          ∑ t ∈ Xb', (((Xb'.filter (· ≤ t)).card : ℤ) - (ba : ℤ)) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm]
      rw [hsub]
      refine sum_le_sum fun t _ => ?_
      rw [hwalk_eq t]
      have hle : (Xa.filter (· ≤ t)).card ≤ ba := by
        rw [← hXa_card]; exact card_le_card (filter_subset _ _)
      have hlez : ((Xa.filter (· ≤ t)).card : ℤ) ≤ (ba : ℤ) := by exact_mod_cast hle
      linarith
    have h2 := two_mul_sum_card_filter_le Xb'
    rw [hXb'_card] at h2
    have h2z : 2 * ∑ t ∈ Xb', ((Xb'.filter (· ≤ t)).card : ℤ) = (((ba + d) * (ba + d + 1) : ℕ) : ℤ) := by
      exact_mod_cast h2
    rw [hXb'_card] at h1
    linarith
  -- Lower bound on mb term
  have hmb_val : (d : ℤ) ≤ walk w 1 a b ((mb : ℕ) + 1) := by
    rw [hwalk_eq mb]
    have hall_b : Xb'.filter (· ≤ mb) = Xb' := by
      ext s; simp only [mem_filter, and_iff_left_iff_imp]
      intro hs
      exact le_max' (turnsOf w b) s (mem_of_mem_erase hs)
    have hle_a : (Xa.filter (· ≤ mb)).card ≤ ba := by
      rw [← hXa_card]; exact card_le_card (filter_subset _ _)
    rw [hall_b, hXb'_card]
    have hlez : ((Xa.filter (· ≤ mb)).card : ℤ) ≤ (ba : ℤ) := by exact_mod_cast hle_a
    push_cast
    linarith
  -- Combine all bounds!
  have hX3z : (((n - 2) * ba : ℕ) : ℤ) ≤ (X3.card : ℤ) := by exact_mod_cast hX3_card
  have hprod_le : (((n - 2) * ba : ℕ) : ℤ) * (d : ℤ) ≤ (X3.card : ℤ) * (d : ℤ) :=
    mul_le_mul_of_nonneg_right hX3z (Nat.cast_nonneg d)
  have hstrict : 2 * (((n - 2) * ba : ℕ) : ℤ) * (d : ℤ) < 2 * (ba : ℤ) * (ba : ℤ) := by
    push_cast at hXa_sum hXb'_sum hprod_le ⊢
    nlinarith [show (1 : ℤ) ≤ (d : ℤ) by exact_mod_cast hd_pos]
  have hnat_lt : 2 * ((n - 2) * ba) * d < 2 * ba * ba := by exact_mod_cast hstrict
  have hnd_lt : (n - 2) * d < ba := by nlinarith
  have hdiv_ge : d + 1 ≤ (ba + n - 3) / (n - 2) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : (d + 1) * (n - 2) = (n - 2) * d + (n - 2) := by ring
    omega
  omega
