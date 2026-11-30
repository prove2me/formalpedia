-- Prove2me | solution 1 for QuarticGauss390.EigenBound.eq_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:11:25.421133+00:00
-- url     : https://prove2.me/submissions/5e666f1f-6759-4ee3-a6d4-22e356cdc630

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_63.hex_13.Def_QuarticGauss390_EigenBound_Moments

open Matrix
open QuarticGauss390.EigenBound

namespace QG390Alg

variable {n : ℕ} (C : CAR n)

theorem c_sq (i : Fin (2 * n)) : C.c i * C.c i = 1 := by
  have h := C.anticomm i i
  rw [if_pos rfl, ← two_smul ℂ] at h
  exact smul_right_injective (Op n) two_ne_zero h

theorem c_anti {i j : Fin (2 * n)} (h : i ≠ j) : C.c i * C.c j = -(C.c j * C.c i) := by
  have := C.anticomm i j
  rw [if_neg h] at this
  exact eq_neg_of_add_eq_zero_left this


noncomputable def prodL (L : List (Fin (2 * n))) : Op n := (L.map C.c).prod

@[simp] theorem prodL_nil : prodL C [] = 1 := rfl

@[simp] theorem prodL_cons (a : Fin (2 * n)) (L : List (Fin (2 * n))) :
    prodL C (a :: L) = C.c a * prodL C L := by
  simp [prodL]

theorem prodL_append (L₁ L₂ : List (Fin (2 * n))) :
    prodL C (L₁ ++ L₂) = prodL C L₁ * prodL C L₂ := by
  simp [prodL]

theorem prodL_singleton (a : Fin (2 * n)) : prodL C [a] = C.c a := by simp

theorem c_mul_prodL (i : Fin (2 * n)) (L : List (Fin (2 * n))) :
    C.c i * prodL C L = (-1 : ℂ) ^ (L.length + L.count i) • (prodL C L * C.c i) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [prodL_cons]
    by_cases h : a = i
    · subst h
      rw [← mul_assoc, c_sq, one_mul, ih, smul_mul_assoc, mul_assoc, c_sq, mul_one,
        smul_smul, ← pow_add]
      have he : Even (((a :: L).length + List.count a (a :: L)) + (L.length + List.count a L)) := by
        simp only [List.length_cons, List.count_cons_self]
        exact ⟨L.length + List.count a L + 1, by ring⟩
      rw [he.neg_one_pow, one_smul]
    · rw [← mul_assoc, c_anti C (Ne.symm h), neg_mul, mul_assoc, ih]
      have hc : List.count i (a :: L) = List.count i L := by
        simp [h]
      simp only [List.length_cons, hc, mul_smul_comm, ← mul_assoc]
      rw [show L.length + 1 + List.count i L = (L.length + List.count i L) + 1 by ring, pow_succ]
      simp [neg_smul]

theorem trace_eq_zero_of_anticomm (X : Op n) (i : Fin (2 * n))
    (h : C.c i * X = -(X * C.c i)) : X.trace = 0 := by
  have h1 : X.trace = (C.c i * (X * C.c i)).trace := by
    rw [trace_mul_comm, mul_assoc, c_sq, mul_one]
  rw [← mul_assoc, h, neg_mul, trace_neg, mul_assoc, c_sq, mul_one] at h1
  have : (2 : ℂ) * X.trace = 0 := by linear_combination h1
  simpa using this


def oddSet (L : List (Fin (2 * n))) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun i => Odd (L.count i))

theorem trace_prodL_eq_zero (L : List (Fin (2 * n))) (hL : Even L.length)
    (hne : (oddSet L).Nonempty) : (prodL C L).trace = 0 := by
  obtain ⟨i, hi⟩ := hne
  simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  apply trace_eq_zero_of_anticomm C _ i
  rw [c_mul_prodL, (hL.add_odd hi).neg_one_pow, neg_one_smul]

theorem oddSet_append (L₁ L₂ : List (Fin (2 * n))) :
    oddSet (L₁ ++ L₂) = symmDiff (oddSet L₁) (oddSet L₂) := by
  ext i
  simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and, List.count_append,
    Finset.mem_symmDiff, Nat.odd_add]
  rw [← Nat.not_odd_iff_even]
  tauto

theorem oddSet_of_nodup (L : List (Fin (2 * n))) (hL : L.Nodup) : oddSet L = L.toFinset := by
  ext i
  simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  by_cases h : i ∈ L
  · rw [List.count_eq_one_of_mem hL h]; simp [h]
  · rw [List.count_eq_zero_of_not_mem h]; simp [h]

theorem oddSet_sort (S : Finset (Fin (2 * n))) : oddSet (S.sort (· ≤ ·)) = S := by
  rw [oddSet_of_nodup _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem prodL_perm {L L' : List (Fin (2 * n))} (h : L.Perm L') :
    prodL C L = prodL C L' ∨ prodL C L = -prodL C L' := by
  induction h with
  | nil => exact Or.inl rfl
  | cons x _ ih =>
    rcases ih with h | h
    · left; simp [h]
    · right; simp [h]
  | swap x y l =>
    by_cases hxy : x = y
    · subst hxy; left; rfl
    · right
      simp only [prodL_cons, ← mul_assoc, c_anti C (Ne.symm hxy), neg_mul]
  | trans _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
    · left; rw [h1, h2]
    · right; rw [h1, h2]
    · right; rw [h1, h2]
    · left; rw [h1, h2, neg_neg]

theorem prodL_conjTranspose (L : List (Fin (2 * n))) : (prodL C L)ᴴ = prodL C L.reverse := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [prodL_cons, conjTranspose_mul, ih, (C.herm a).eq, List.reverse_cons, prodL_append,
      prodL_singleton]

theorem prodL_mul_reverse (L : List (Fin (2 * n))) : prodL C L * prodL C L.reverse = 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [prodL_cons, List.reverse_cons, prodL_append, prodL_singleton]
    calc C.c a * prodL C L * (prodL C L.reverse * C.c a)
        = C.c a * (prodL C L * prodL C L.reverse) * C.c a := by noncomm_ring
      _ = 1 := by rw [ih, mul_one, c_sq]

theorem prodL_mul_c_of_not_mem (L : List (Fin (2 * n))) (a : Fin (2 * n)) (ha : a ∉ L) :
    prodL C L * C.c a = (-1 : ℂ) ^ L.length • (C.c a * prodL C L) := by
  rw [c_mul_prodL, List.count_eq_zero_of_not_mem ha, add_zero, smul_smul, ← pow_add,
    ← two_mul, pow_mul]
  simp

theorem prodL_reverse_of_nodup (L : List (Fin (2 * n))) (hL : L.Nodup) :
    prodL C L.reverse = (-1 : ℂ) ^ (L.length.choose 2) • prodL C L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.reverse_cons, prodL_append, prodL_singleton, ih hL.2, smul_mul_assoc,
      prodL_mul_c_of_not_mem C L a hL.1, smul_smul, ← pow_add, prodL_cons, List.length_cons,
      Nat.choose_succ_succ', Nat.choose_one_right, add_comm (L.length.choose 2)]

theorem monomial_eq (S : Finset (Fin (2 * n))) : monomial C S = prodL C (S.sort (· ≤ ·)) := rfl

theorem monomial_conjTranspose (S : Finset (Fin (2 * n))) (hS : S.card = 4) :
    (monomial C S)ᴴ = monomial C S := by
  rw [monomial_eq, prodL_conjTranspose, prodL_reverse_of_nodup _ _ (Finset.sort_nodup _ _),
    Finset.length_sort, hS, show Nat.choose 4 2 = 6 by decide]
  norm_num

theorem monomial_sq (S : Finset (Fin (2 * n))) (hS : S.card = 4) :
    monomial C S * monomial C S = 1 := by
  conv_lhs => rhs; rw [← monomial_conjTranspose C S hS]
  rw [monomial_eq, prodL_conjTranspose, prodL_mul_reverse]

theorem trace_monomial_mul (S T : Finset (Fin (2 * n))) (hS : S.card = 4) (hT : T.card = 4) :
    (monomial C S * monomial C T).trace = if S = T then ((2 : ℂ) ^ n) else 0 := by
  split_ifs with h
  · subst h; rw [monomial_sq C S hS, trace_one]; simp
  · rw [monomial_eq, monomial_eq, ← prodL_append]
    apply trace_prodL_eq_zero
    · rw [List.length_append, Finset.length_sort, Finset.length_sort, hS, hT]; decide
    · rw [oddSet_append, oddSet_sort, oddSet_sort, Finset.nonempty_iff_ne_empty]
      intro he
      exact h (symmDiff_eq_bot.mp he)

theorem trace_monomial (S : Finset (Fin (2 * n))) (hS : S.card = 4) :
    (monomial C S).trace = 0 := by
  rw [monomial_eq]
  apply trace_prodL_eq_zero
  · rw [Finset.length_sort, hS]; decide
  · rw [oddSet_sort, ← Finset.card_pos, hS]; norm_num

theorem normTrace_one : normTrace n (1 : Op n) = 1 := by
  simp [normTrace, trace_one]





def Overlap {n : ℕ} (p q : Pair n) : Prop :=
  p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 ∨ p.1.2 = q.1.1 ∨ p.1.2 = q.1.2


def pairU {n : ℕ} (p q : Pair n) : Finset (Fin (2 * n)) := {p.1.1, p.1.2, q.1.1, q.1.2}

theorem pair_ne {n : ℕ} (p : Pair n) : p.1.1 ≠ p.1.2 := ne_of_lt p.2

theorem pair_ext {n : ℕ} {p q : Pair n} (h1 : p.1.1 = q.1.1) (h2 : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

theorem pair_finset_eq {m : ℕ} {a b c d : Fin m} (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset (Fin m)) = {c, d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : Finset (Fin m)) := h ▸ by simp
  have hb : b ∈ ({c, d} : Finset (Fin m)) := h ▸ by simp
  have hc : c ∈ ({a, b} : Finset (Fin m)) := h.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rw [Fin.lt_def] at hab hcd
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with h | h <;>
    first
    | exact ⟨rfl, rfl⟩
    | (exfalso; subst h; omega)
    | (exfalso; omega)
    | (constructor <;> omega)

theorem qOp_eq (p : Pair n) : qOp C p = Complex.I • prodL C [p.1.1, p.1.2] := by
  simp [qOp]

theorem qOp_conjTranspose (p : Pair n) : (qOp C p)ᴴ = qOp C p := by
  unfold qOp
  rw [conjTranspose_smul, conjTranspose_mul, (C.herm _).eq, (C.herm _).eq,
    c_anti C (pair_ne p).symm]
  simp [Complex.conj_I]

theorem qOp_sq (p : Pair n) : qOp C p * qOp C p = 1 := by
  unfold qOp
  rw [smul_mul_smul_comm, Complex.I_mul_I]
  have h : C.c p.1.1 * C.c p.1.2 * (C.c p.1.1 * C.c p.1.2) = -1 := by
    calc _ = C.c p.1.1 * (C.c p.1.2 * C.c p.1.1) * C.c p.1.2 := by noncomm_ring
      _ = -(C.c p.1.1 * C.c p.1.1 * (C.c p.1.2 * C.c p.1.2)) := by
          rw [c_anti C (pair_ne p).symm]; noncomm_ring
      _ = -1 := by rw [c_sq, c_sq, one_mul]
  rw [h]; simp

theorem qq_eq (p q : Pair n) :
    qOp C p * qOp C q = -prodL C [p.1.1, p.1.2, q.1.1, q.1.2] := by
  unfold qOp
  rw [smul_mul_smul_comm, Complex.I_mul_I]
  simp [prodL, mul_assoc]

theorem ab_mul_prodL (a b : Fin (2 * n)) (L : List (Fin (2 * n))) :
    C.c a * C.c b * prodL C L =
      ((-1 : ℂ) ^ (L.length + L.count a) * (-1) ^ (L.length + L.count b)) •
        (prodL C L * (C.c a * C.c b)) := by
  rw [mul_assoc, c_mul_prodL C b, mul_smul_comm, ← mul_assoc, c_mul_prodL C a, smul_mul_assoc,
    smul_smul, mul_assoc]
  congr 1; ring

theorem qq_comm_sign (p q : Pair n) :
    qOp C p * qOp C q =
      ((-1 : ℂ) ^ (2 + [q.1.1, q.1.2].count p.1.1) * (-1) ^ (2 + [q.1.1, q.1.2].count p.1.2)) •
        (qOp C q * qOp C p) := by
  have hY : C.c q.1.1 * C.c q.1.2 = prodL C [q.1.1, q.1.2] := by simp
  unfold qOp
  rw [smul_mul_smul_comm, smul_mul_smul_comm, hY, ab_mul_prodL]
  simp only [List.length_cons, List.length_nil]
  rw [smul_comm]

theorem qq_comm_of_not_overlap (p q : Pair n) (h : ¬ Overlap p q) :
    qOp C p * qOp C q = qOp C q * qOp C p := by
  unfold Overlap at h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [qq_comm_sign]
  simp [List.count_cons, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

theorem qq_anticomm_of_overlap (p q : Pair n) (h : Overlap p q) (hne : p ≠ q) :
    qOp C p * qOp C q = -(qOp C q * qOp C p) := by
  have hp := p.2
  have hq := q.2
  rw [qq_comm_sign]
  rcases h with h | h | h | h
  · have h2 : p.1.2 ≠ q.1.2 := fun h' => hne (pair_ext h h')
    have h3 : p.1.2 ≠ q.1.1 := by rw [← h]; exact (pair_ne p).symm
    have h4 : q.1.2 ≠ p.1.1 := by rw [h]; exact (pair_ne q).symm
    simp [List.count_cons, h, Ne.symm h2, Ne.symm h3, h4, pair_ne q, (pair_ne q).symm, pow_succ]
  · have h3 : p.1.2 ≠ q.1.2 := by rw [← h]; exact (pair_ne p).symm
    have h5 : q.1.1 ≠ p.1.1 := by rw [h]; exact pair_ne q
    have h6 : q.1.1 ≠ p.1.2 := by
      intro e; rw [Fin.lt_def] at hp hq; rw [e] at hq; rw [h] at hp; omega
    simp [List.count_cons, h, Ne.symm h3, h5, h6, pair_ne q, (pair_ne q).symm, pow_succ]
  · have h5 : q.1.1 ≠ p.1.1 := by rw [← h]; exact (pair_ne p).symm
    have h6 : q.1.2 ≠ p.1.1 := by
      intro e; rw [Fin.lt_def] at hp hq; rw [← e] at hp; rw [← h] at hq; omega
    have h7 : q.1.2 ≠ p.1.2 := by rw [h]; exact (pair_ne q).symm
    simp [List.count_cons, h, h5, h6, h7, pair_ne q, (pair_ne q).symm, pow_succ]
  · have h5 : q.1.1 ≠ p.1.1 := fun e => hne (pair_ext e.symm h)
    have h6 : q.1.2 ≠ p.1.1 := by rw [← h]; exact (pair_ne p).symm
    have h7 : q.1.1 ≠ p.1.2 := by rw [h]; exact pair_ne q
    simp [List.count_cons, h, h5, h6, h7, pair_ne q, (pair_ne q).symm, pow_succ]

theorem toFinset_pair (a b : Fin (2 * n)) : [a, b].toFinset = ({a, b} : Finset _) := by
  ext; simp

theorem oddSet_pair (p : Pair n) : oddSet [p.1.1, p.1.2] = ({p.1.1, p.1.2} : Finset _) := by
  rw [oddSet_of_nodup _ (by simp [pair_ne p]), toFinset_pair]

theorem oddSet_qq (p q : Pair n) :
    oddSet [p.1.1, p.1.2, q.1.1, q.1.2] =
      symmDiff ({p.1.1, p.1.2} : Finset _) ({q.1.1, q.1.2} : Finset _) := by
  rw [show [p.1.1, p.1.2, q.1.1, q.1.2] = [p.1.1, p.1.2] ++ [q.1.1, q.1.2] from rfl,
    oddSet_append, oddSet_pair, oddSet_pair]

theorem normTrace_qq (p q : Pair n) :
    normTrace n (qOp C p * qOp C q) = if p = q then 1 else 0 := by
  split_ifs with h
  · subst h; rw [qOp_sq, normTrace_one]
  · rw [normTrace, qq_eq, trace_neg, trace_prodL_eq_zero, neg_zero, mul_zero]
    · simp only [List.length_cons, List.length_nil]; decide
    · rw [oddSet_qq, Finset.nonempty_iff_ne_empty]
      intro he
      obtain ⟨h1, h2⟩ := pair_finset_eq p.2 q.2 (symmDiff_eq_bot.mp he)
      exact h (pair_ext h1 h2)

theorem trace_monomial_qq_of_overlap (S : Finset (Fin (2 * n))) (hS : S.card = 4)
    (p q : Pair n) (h : Overlap p q) :
    (monomial C S * qOp C p * qOp C q).trace = 0 := by
  rw [mul_assoc, qq_eq, mul_neg, trace_neg, monomial_eq, ← prodL_append, trace_prodL_eq_zero,
    neg_zero]
  · rw [List.length_append, Finset.length_sort, hS]
    simp only [List.length_cons, List.length_nil]; decide
  · rw [oddSet_append, oddSet_sort, oddSet_qq, Finset.nonempty_iff_ne_empty]
    intro he
    have heq := symmDiff_eq_bot.mp he
    have hcard : (symmDiff ({p.1.1, p.1.2} : Finset (Fin (2 * n))) {q.1.1, q.1.2}).card ≤ 2 := by
      rcases h with h | h | h | h
      · refine (Finset.card_le_card (t := {p.1.2, q.1.2}) ?_).trans Finset.card_le_two
        intro i hi
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rw [h] at hi; tauto
      · refine (Finset.card_le_card (t := {p.1.2, q.1.1}) ?_).trans Finset.card_le_two
        intro i hi
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rw [h] at hi; tauto
      · refine (Finset.card_le_card (t := {p.1.1, q.1.2}) ?_).trans Finset.card_le_two
        intro i hi
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rw [h] at hi; tauto
      · refine (Finset.card_le_card (t := {p.1.1, q.1.1}) ?_).trans Finset.card_le_two
        intro i hi
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rw [h] at hi; tauto
    rw [← heq, hS] at hcard
    omega

theorem qq_nodup (p q : Pair n) (h : ¬ Overlap p q) : [p.1.1, p.1.2, q.1.1, q.1.2].Nodup := by
  unfold Overlap at h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [pair_ne p, pair_ne q, h1, h2, h3, h4]

theorem pairU_card (p q : Pair n) (h : ¬ Overlap p q) : (pairU p q).card = 4 := by
  have := List.toFinset_card_of_nodup (qq_nodup p q h)
  rw [show (pairU p q) = [p.1.1, p.1.2, q.1.1, q.1.2].toFinset by ext; simp [pairU]]
  rw [this]; rfl

theorem qq_eq_monomial (p q : Pair n) (h : ¬ Overlap p q) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ qOp C p * qOp C q = ε • monomial C (pairU p q) := by
  have hperm : [p.1.1, p.1.2, q.1.1, q.1.2].Perm ((pairU p q).sort (· ≤ ·)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (qq_nodup p q h) (Finset.sort_nodup _ _)
    rw [Finset.sort_toFinset]; ext; simp [pairU]
  rw [qq_eq, monomial_eq]
  rcases prodL_perm C hperm with e | e
  · exact ⟨-1, Or.inr rfl, by rw [e]; simp⟩
  · exact ⟨1, Or.inl rfl, by rw [e]; simp⟩



theorem pairsIn_card (W : Finset (Fin (2 * n))) :
    (Finset.univ.filter (fun p : Pair n => p.1.1 ∈ W ∧ p.1.2 ∈ W)).card = W.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun p _ => ({p.1.1, p.1.2} : Finset _)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_powersetCard, Finset.card_pair (pair_ne p)]
    refine ⟨?_, rfl⟩
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hp.1
    · exact hp.2
  · intro p _ q _ he
    obtain ⟨h1, h2⟩ := pair_finset_eq p.2 q.2 he
    exact pair_ext h1 h2
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT.2
    have hx : x ∈ W := hT.1 (by simp)
    have hy : y ∈ W := hT.1 (by simp)
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨⟨(x, y), hlt⟩, by simp [hx, hy], rfl⟩
    · exact ⟨⟨(y, x), hlt⟩, by simp [hx, hy], Finset.pair_comm _ _⟩

end QG390Alg


open Matrix QuarticGauss390.EigenBound QG390Alg in
theorem solution {n : ℕ} (hn : 2 ≤ n) (C : CAR n) :
    (∀ ρ : Op n, IsDensity ρ → ∀ p : Pair n, momentMatrix C ρ p p = 1) ∧
    (∀ ρ : Op n, IsDensity ρ → ∀ A : Matrix (Pair n) (Pair n) ℝ, A.IsSymm →
      expect ρ (coefHam C A) = (((A * momentMatrix C ρ).trace : ℝ) : ℂ)) ∧
    (∀ A : Matrix (Pair n) (Pair n) ℝ, A.IsSymm →
      normTrace n (coefHam C A) = ((A.trace : ℝ) : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hρ p
    simp only [momentMatrix, of_apply]
    rw [Matrix.mul_assoc, qOp_sq, Matrix.mul_one, hρ.2, Complex.one_re]
  · intro ρ hρ A hA
    have hAs : ∀ p r, A r p = A p r := fun p r => by
      simpa using congrFun (congrFun hA p) r
    have hconj : ∀ p r, (ρ * qOp C r * qOp C p).trace = star ((ρ * qOp C p * qOp C r).trace) := by
      intro p r
      rw [← trace_conjTranspose]
      simp only [conjTranspose_mul, qOp_conjTranspose, hρ.1.1.eq]
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    have hexp : expect ρ (coefHam C A) =
        ∑ p, ∑ r, (A p r : ℂ) * (ρ * qOp C p * qOp C r).trace := by
      simp only [expect, coefHam, Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul,
        smul_eq_mul, Matrix.mul_assoc]
    set S := ∑ p, ∑ r, (A p r : ℂ) * (ρ * qOp C p * qOp C r).trace with hSdef
    have hS : (starRingEnd ℂ) S = S := by
      rw [hSdef, map_sum]
      simp only [map_sum, map_mul, Complex.conj_ofReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
      rw [hAs, hconj r p]
      rfl
    have hre : S = (S.re : ℂ) := (Complex.conj_eq_iff_re.mp hS).symm
    have hre2 : S.re = (A * momentMatrix C ρ).trace := by
      rw [hSdef, Complex.re_sum]
      simp only [Complex.re_sum, Complex.re_ofReal_mul]
      have htrAM : (A * momentMatrix C ρ).trace =
          ∑ p, ∑ r, A p r * momentMatrix C ρ r p := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [htrAM]
      simp only [momentMatrix, of_apply]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
      rw [hconj r p]
      simp
    rw [hexp, hre, hre2]
  · intro A hA
    have hq : ∀ p r, ((2:ℂ) ^ n)⁻¹ * ((A p r : ℂ) • (qOp C p * qOp C r)).trace =
        (A p r : ℂ) * (if p = r then 1 else 0) := by
      intro p r
      have h := normTrace_qq C p r
      unfold normTrace at h
      rw [trace_smul, smul_eq_mul, mul_left_comm, h]
    have htrA : A.trace = ∑ p, A p p := rfl
    unfold normTrace coefHam
    simp_rw [trace_sum, Finset.mul_sum, hq]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, htrA]
    push_cast
    rfl

