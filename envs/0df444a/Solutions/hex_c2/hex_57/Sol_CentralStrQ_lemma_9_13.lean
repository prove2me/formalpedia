-- Prove2me | solution 1 for CentralStrQ.lemma_9_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:31:23.98395+00:00
-- url     : https://prove2.me/submissions/020586ac-130f-408f-a258-8027c292cd5a

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_40.hex_51.Def_CentralStrQ_PLCPBitvector
import Definitions.hex_d5.hex_40.Def_CentralStrQ_LCPProfile
import Definitions.hex_a5.hex_c0.Def_CentralStrQ_SyncSet
import Theorems.hex_4c.hex_13.Thm_CentralStrQ_lemma_8_3
import Theorems.hex_e4.hex_97.Thm_CentralStrQ_lemma_9_4
import Theorems.hex_3a.hex_cf.Thm_CentralStrQ_lemma_9_12

set_option autoImplicit false
set_option linter.unusedVariables false

namespace CSQ913
open CentralStrQ

def blk (f : ℕ → ℕ) (p : ℕ) : List Bool := List.replicate (f (p - 1) - f p) false ++ [true]

def body (f : ℕ → ℕ) (a m : ℕ) : List Bool := (List.range' (a + 1) m).flatMap (blk f)

theorem body_zero (f : ℕ → ℕ) (a : ℕ) : body f a 0 = [] := by simp [body]

theorem body_succ (f : ℕ → ℕ) (a m : ℕ) :
    body f a (m + 1) = body f a m ++ (List.replicate (f (a + m) - f (a + m + 1)) false ++ [true]) := by
  unfold body
  rw [List.range'_concat, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blk]
  rw [show a + 1 + 1 * m - 1 = a + m by omega, show a + 1 + 1 * m = a + m + 1 by omega]

theorem body_add (f : ℕ → ℕ) (a m n : ℕ) : body f a (m + n) = body f a m ++ body f (a + m) n := by
  unfold body
  rw [show a + m + 1 = a + 1 + 1 * m by omega, ← List.range'_append, List.flatMap_append]

theorem count_body (f : ℕ → ℕ) (a : ℕ) : ∀ m, (body f a m).count true = m
  | 0 => by simp [body_zero]
  | m + 1 => by
    rw [body_succ, List.count_append, count_body f a m]
    simp [List.count_replicate]

theorem length_body (f : ℕ → ℕ) (a : ℕ) :
    ∀ m, (∀ p, a ≤ p → p < a + m → f (p + 1) ≤ f p) → (body f a m).length + f (a + m) = m + f a
  | 0, _ => by simp [body_zero]
  | m + 1, h => by
    have ih := length_body f a m (fun p h1 h2 => h p h1 (by omega))
    have h1 := h (a + m) (by omega) (by omega)
    rw [body_succ]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    rw [show a + (m + 1) = a + m + 1 by omega]
    omega

theorem body_last (f : ℕ → ℕ) (a m : ℕ) :
    ∃ P : List Bool, true :: body f a m = P ++ [true] ∧ P.count true = m := by
  cases m with
  | zero => exact ⟨[], by simp [body_zero], by simp⟩
  | succ m =>
    refine ⟨true :: (body f a m ++ List.replicate (f (a + m) - f (a + m + 1)) false), ?_, ?_⟩
    · rw [body_succ]; simp
    · simp [List.count_replicate, count_body]

theorem occ_append (P Q : List Bool) (b : Bool) :
    occurrences (P ++ Q) b = occurrences P b ++ (occurrences Q b).map (fun x => P.length + x) := by
  unfold occurrences
  rw [List.length_append, ← List.range'_append, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro i hi
    rw [List.mem_range'] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    rw [List.getElem?_append_left (by omega)]
  · rw [show 1 + 1 * P.length = P.length + 1 by omega, ← List.map_add_range', List.filter_map]
    congr 1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range'] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    simp only [Function.comp_apply]
    rw [List.getElem?_append_right (by omega)]
    congr 3; omega

theorem occ_length (b : Bool) : ∀ L : List Bool, (occurrences L b).length = L.count b
  | [] => by simp [occurrences]
  | c :: L => by
    rw [show c :: L = [c] ++ L from rfl, occ_append, List.length_append, List.length_map,
      occ_length b L, List.count_append]
    congr 1
    cases b <;> cases c <;> decide

theorem select_mid (P R : List Bool) (r : ℕ) (hr : P.count true + 1 = r) :
    select (P ++ true :: R) r true = ((P.length + 1 : ℕ) : ℕ∞) := by
  have ho : occurrences (P ++ true :: R) true =
      occurrences P true ++ ((P.length + 1) :: (occurrences R true).map (fun x => P.length + (1 + x))) := by
    rw [occ_append, show true :: R = [true] ++ R from rfl, occ_append]
    have : occurrences [true] true = [1] := by decide
    rw [this]; simp [Function.comp_def]
  have hl := occ_length true P
  unfold select
  rw [dif_pos (by rw [ho]; simp; omega)]
  congr 1
  simp only [ho]
  rw [List.getElem_append_right (by omega)]
  simp only [show r - 1 - (occurrences P true).length = 0 by omega, List.getElem_cons_zero]

theorem unary_factor (f : ℕ → ℕ) (d m m1 m2 : ℕ) (h12 : m1 ≤ m2) (h2 : m2 ≤ m) :
    select (true :: body f d m) (m1 + 1) true = ((1 + (body f d m1).length : ℕ) : ℕ∞) ∧
    select (true :: body f d m) (m2 + 1) true = ((1 + (body f d m2).length : ℕ) : ℕ∞) ∧
    factor (true :: body f d m) (1 + (body f d m1).length) (1 + (body f d m2).length + 1) =
      true :: body f (d + m1) (m2 - m1) := by
  have e1 : body f d m = body f d m1 ++ (body f (d + m1) (m2 - m1) ++ body f (d + m2) (m - m2)) := by
    rw [show m = m1 + ((m2 - m1) + (m - m2)) by omega, body_add, body_add,
      show d + m1 + (m2 - m1) = d + m2 by omega]
    congr 3; omega
  have e2 : body f d m2 = body f d m1 ++ body f (d + m1) (m2 - m1) := by
    rw [← body_add]; congr 1; omega
  obtain ⟨P1, hP1, hc1⟩ := body_last f d m1
  obtain ⟨P2, hP2, hc2⟩ := body_last f d m2
  have hl1 : (body f d m1).length = P1.length := by
    have := congrArg List.length hP1; simp at this; omega
  have hl2 : (body f d m2).length = P2.length := by
    have := congrArg List.length hP2; simp at this; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, ← List.cons_append, hP1, List.append_assoc, List.singleton_append,
      select_mid _ _ (m1 + 1) (by omega)]
    rw [hl1, Nat.add_comm]
  · rw [e1, ← List.append_assoc, ← e2, ← List.cons_append, hP2, List.append_assoc,
      List.singleton_append, select_mid _ _ (m2 + 1) (by omega)]
    rw [hl2, Nat.add_comm]
  · rw [e1, ← List.cons_append, hP1, List.append_assoc, List.singleton_append]
    unfold factor
    rw [e2, List.length_append, hl1, show 1 + P1.length - 1 = P1.length by omega,
      List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append,
      show 1 + (P1.length + (body f (d + m1) (m2 - m1)).length) + 1 - (1 + P1.length) =
        (body f (d + m1) (m2 - m1)).length + 1 by omega, List.take_succ_cons,
      List.take_append_of_le_length (le_refl _), List.take_length]

theorem factor_append' (B : List Bool) {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    factor B a b ++ factor B b c = factor B a c := by
  unfold factor
  have : c - a = (b - a) + (c - b) := by omega
  rw [this, List.take_add, List.drop_drop]
  congr 3; omega

theorem factor_ext (B L : List Bool) {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ B.length + 1)
    (hL : L.length = b - a) (h : ∀ t, t < b - a → B[a - 1 + t]? = L[t]?) : factor B a b = L := by
  apply List.ext_getElem?
  intro t
  unfold factor
  rw [List.getElem?_take, List.getElem?_drop]
  split_ifs with ht
  · exact h t ht
  · rw [List.getElem?_eq_none (by omega)]

section Bits
variable {α : Type} [LinearOrder α]

theorem plcpBits_get (T : List α) {y : ℕ} (hy1 : 1 ≤ y) (hy : y ≤ 2 * T.length) :
    (plcpBits T)[y - 1]? = some ((List.range' 1 T.length).any fun j => 2 * j + PLCP T j == y) := by
  unfold plcpBits
  rw [List.getElem?_map, List.getElem?_range' (by omega)]
  simp only [Option.map_some]
  rw [show 1 + 1 * (y - 1) = y by omega]

theorem length_plcpBits (T : List α) : (plcpBits T).length = 2 * T.length := by simp [plcpBits]

theorem mark_true (T : List α) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ T.length) :
    (plcpBits T)[2 * j + PLCP T j - 1]? = some true := by
  have h2 := (CentralStrQ.lemma_9_4 T).2.1 j hj1 hj
  rw [plcpBits_get T h2.1 h2.2]
  congr 1
  rw [List.any_eq_true]
  exact ⟨j, List.mem_range'.2 ⟨j - 1, by omega, by omega⟩, by simp⟩

theorem gap_false (T : List α) {j y : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ T.length)
    (hy1 : 2 * j + PLCP T j < y) (hy2 : y < 2 * (j + 1) + PLCP T (j + 1)) :
    (plcpBits T)[y - 1]? = some false := by
  have hm := (CentralStrQ.lemma_9_4 T).1
  have h2 := (CentralStrQ.lemma_9_4 T).2.1 (j + 1) (by omega) hj
  rw [plcpBits_get T (by omega) (by omega)]
  congr 1
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
  rintro ⟨j', hj', he⟩
  rw [List.mem_range'] at hj'
  simp only [beq_iff_eq] at he
  rcases lt_trichotomy j' j with h | h | h
  · have := hm j' j (by omega) h (by omega); omega
  · subst h; omega
  · rcases Nat.lt_or_ge j' (j + 1) with h' | h'
    · omega
    · rcases Nat.eq_or_lt_of_le h' with h'' | h''
      · subst h''; omega
      · have := hm (j + 1) j' (by omega) h'' (by omega); omega

theorem factor_single (T : List α) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ T.length) :
    factor (plcpBits T) (2 * j + PLCP T j) (2 * j + PLCP T j + 1) = [true] := by
  have h2 := (CentralStrQ.lemma_9_4 T).2.1 j hj1 hj
  apply factor_ext _ _ (by omega) (by rw [length_plcpBits]; omega) (by simp)
  intro t ht
  have : t = 0 := by omega
  subst this
  rw [Nat.add_zero, mark_true T hj1 hj]; rfl

theorem factor_consec (T : List α) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ T.length) :
    factor (plcpBits T) (2 * j + PLCP T j) (2 * (j + 1) + PLCP T (j + 1)) =
      true :: List.replicate (2 * (j + 1) + PLCP T (j + 1) - (2 * j + PLCP T j) - 1) false := by
  have h2 := (CentralStrQ.lemma_9_4 T).2.1 (j + 1) (by omega) hj
  have h1 := (CentralStrQ.lemma_9_4 T).2.1 j hj1 (by omega)
  have hm := (CentralStrQ.lemma_9_4 T).1 j (j + 1) hj1 (by omega) hj
  apply factor_ext _ _ (by omega) (by rw [length_plcpBits]; omega) (by simp; omega)
  intro t ht
  rcases t with _ | t
  · rw [Nat.add_zero, mark_true T hj1 (by omega)]; rfl
  · rw [show 2 * j + PLCP T j - 1 + (t + 1) = (2 * j + PLCP T j + t + 1) - 1 by omega,
      gap_false T hj1 hj (by omega) (by omega)]
    simp only [List.getElem?_cons_succ]
    rw [List.getElem?_replicate, if_pos (by omega)]


theorem rev_body (T : List α) (q : ℕ → ℕ) (c d u : ℕ) (hdu : d ≤ u) (hcu : c - u ≤ T.length) :
    ∀ n, u + n < c → (∀ p, u ≤ p → p ≤ u + n → PLCP T (c - p) + d = p + q p) →
      (true :: body q u n).reverse =
        factor (plcpBits T) (2 * (c - (u + n)) + PLCP T (c - (u + n)))
          (2 * (c - u) + PLCP T (c - u) + 1)
  | 0, hc, _ => by
    rw [body_zero, Nat.add_zero, factor_single T (by omega) hcu]; rfl
  | n + 1, hc, h => by
    have ih := rev_body T q c d u hdu hcu n (by omega) (fun p h1 h2 => h p h1 (by omega))
    have hm := (CentralStrQ.lemma_9_4 T).1 (c - (u + n + 1)) (c - (u + n)) (by omega) (by omega)
      (by omega)
    have e1 := h (u + n) (by omega) (by omega)
    have e2 := h (u + n + 1) (by omega) (by omega)
    rw [body_succ, ← List.cons_append, List.reverse_append, ih, ← Nat.add_assoc]
    rw [← factor_append' _ (by omega) (le_of_lt hm) (by
      have := (CentralStrQ.lemma_9_4 T).1
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · have := this (c - (u + n)) (c - u) (by omega) (by omega) hcu; omega)]
    congr 1
    have hc' : c - (u + n) = c - (u + n + 1) + 1 := by omega
    rw [hc', factor_consec T (by omega) (by omega)]
    simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append]
    congr 2
    rw [← hc']
    omega

end Bits

section Lex
variable {α : Type} [LinearOrder α]

theorem lexSorted_perm (T : List α) (S : Finset ℕ) :
    (lexSorted T S).Perm ((List.range (S.sup id + 1)).filter (· ∈ S)) := by
  unfold lexSorted; exact List.perm_insertionSort _ _

theorem mem_lexSorted (T : List α) (S : Finset ℕ) {x : ℕ} : x ∈ lexSorted T S ↔ x ∈ S := by
  rw [(lexSorted_perm T S).mem_iff]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hx; exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hx), hx⟩

theorem lexSorted_nodup (T : List α) (S : Finset ℕ) : (lexSorted T S).Nodup :=
  (lexSorted_perm T S).nodup_iff.2 (List.nodup_range.filter _)

theorem length_lexSorted (T : List α) (S : Finset ℕ) : (lexSorted T S).length = S.card := by
  have : (lexSorted T S).toFinset = S := by ext; simp [mem_lexSorted]
  rw [← List.toFinset_card_of_nodup (lexSorted_nodup T S), this]

theorem sAt_eq (T : List α) (S : Finset ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 S.card) :
    sAt T S i = (lexSorted T S)[i - 1]'(by rw [length_lexSorted]; simp at hi; omega) := by
  unfold sAt; rw [List.getD_eq_getElem]

theorem sAt_mem (T : List α) (S : Finset ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 S.card) :
    sAt T S i ∈ S := by
  rw [sAt_eq T S hi, ← mem_lexSorted T S]; exact List.getElem_mem _

theorem strAt_labels (T : List α) (τ : ℕ) (S : Finset ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 S.card) :
    strAt (labels T τ S) i = (factor T (labelStart T τ S i) (sAt T S i + 2 * τ)).reverse := by
  simp at hi
  unfold strAt labels
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range']
  rw [show 1 + 1 * (i - 1) = i by omega]

theorem factor_length (T : List α) (a b : ℕ) :
    (factor T a b).length = min (b - a) (T.length - (a - 1)) := by
  simp [factor]

theorem labelStart_le (T : List α) (τ : ℕ) (S : Finset ℕ) (i : ℕ) (hτ : 1 ≤ τ)
    (hs : 1 ≤ sAt T S i) : labelStart T τ S i ≤ sAt T S i := by
  unfold labelStart
  have : sMinus S (sAt T S i) < sAt T S i := by
    unfold sMinus
    rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 (by simp; omega))]
    intro x hx; simp only [Finset.mem_filter] at hx; exact hx.2
  rw [Nat.add_one_le_iff, max_lt_iff]; constructor <;> omega

theorem mark_add (T : List α) : ∀ t a : ℕ, 1 ≤ a → a + t ≤ T.length →
    2 * a + PLCP T a + t ≤ 2 * (a + t) + PLCP T (a + t)
  | 0, a, _, _ => by simp
  | t + 1, a, ha, hat => by
    have ih := mark_add T t a ha (by omega)
    have := (CentralStrQ.lemma_9_4 T).1 (a + t) (a + t + 1) (by omega) (by omega) (by omega)
    rw [show a + (t + 1) = a + t + 1 by omega]; omega

end Lex

end CSQ913

open CentralStrQ CSQ913 in
theorem solution {α : Type} [LinearOrder α] (T : List α) (τ : ℕ) (S : Finset ℕ) (C : ℕ)
    (hτ : 1 ≤ τ) (hτN : 3 * τ ≤ T.length) (hS : S.Nonempty) (hsync : IsSyncSet τ T S)
    (hC : 2 * τ ≤ C) :
    (∑ i ∈ Finset.Icc 1 S.card, (unaryProfile (cappedLCE T S C) (labels T τ S) (2 * τ) i).length ≤
      2 * T.length + 2 * τ * ((Finset.Icc 1 S.card).image (strAt (labels T τ S))).card) ∧
    ∀ i ∈ Finset.Icc 1 S.card, ∀ u v : ℕ, 2 * τ ≤ u → u ≤ v → v ≤ (strAt (labels T τ S) i).length →
      (∀ p ∈ Finset.Icc u v, 0 < profile (cappedLCE T S C) (labels T τ S) i p ∧
        profile (cappedLCE T S C) (labels T τ S) i p < C) →
      PLCP T (sAt T S i + 2 * τ - v) = v - 2 * τ + profile (cappedLCE T S C) (labels T τ S) i v ∧
      ∃ x y : ℕ,
        select (unaryProfile (cappedLCE T S C) (labels T τ S) (2 * τ) i) (u - 2 * τ + 1) true = x ∧
        select (unaryProfile (cappedLCE T S C) (labels T τ S) (2 * τ) i) (v - 2 * τ + 1) true = y ∧
        (factor (unaryProfile (cappedLCE T S C) (labels T τ S) (2 * τ) i) x (y + 1)).reverse =
          factor (plcpBits T) (2 * (sAt T S i + 2 * τ - v) + PLCP T (sAt T S i + 2 * τ - v))
            (2 * (sAt T S i + 2 * τ - u) + PLCP T (sAt T S i + 2 * τ - u) + 1) := by
  obtain ⟨⟨hdisj, -⟩, h2⟩ := CentralStrQ.lemma_9_12 T τ S C hτ hτN hS hsync hC
  have h94 := CentralStrQ.lemma_9_4 T
  have hSsub : S ⊆ Finset.Icc 1 (T.length + 1 - 2 * τ) := hsync.2.2.2.1
  have hA : (cappedLCE T S C).length = (labels T τ S).length - 1 := by simp [cappedLCE, labels]
  have hWlen : (labels T τ S).length = S.card := by simp [labels]
  have hown : ∀ i j, j ∈ owned T τ S i ↔ labelStart T τ S i ≤ j ∧ j ≤ sAt T S i := by
    intro i j; unfold owned; exact Finset.mem_Icc
  have hbasic : ∀ i ∈ Finset.Icc 1 S.card,
      1 ≤ labelStart T τ S i ∧ labelStart T τ S i ≤ sAt T S i ∧ sAt T S i + 2 * τ ≤ T.length + 1 ∧
      (strAt (labels T τ S) i).length = 2 * τ + (sAt T S i - labelStart T τ S i) := by
    intro i hi
    have hs := hSsub (sAt_mem T S hi)
    rw [Finset.mem_Icc] at hs
    have h1 : 1 ≤ labelStart T τ S i := by unfold labelStart; omega
    have h2 := labelStart_le T τ S i hτ hs.1
    refine ⟨h1, h2, by omega, ?_⟩
    rw [strAt_labels T τ S hi, List.length_reverse, factor_length]
    omega
  have hU : ∀ i ∈ Finset.Icc 1 S.card, unaryProfile (cappedLCE T S C) (labels T τ S) (2 * τ) i =
      true :: body (profile (cappedLCE T S C) (labels T τ S) i) (2 * τ)
        (sAt T S i - labelStart T τ S i) := by
    intro i hi
    have hb := hbasic i hi
    rw [unaryProfile, if_pos (by omega), hb.2.2.2,
      show 2 * τ + (sAt T S i - labelStart T τ S i) - 2 * τ = sAt T S i - labelStart T τ S i by omega]
    rfl
  have hmono : ∀ i ∈ Finset.Icc 1 S.card, ∀ p, p < (strAt (labels T τ S) i).length →
      profile (cappedLCE T S C) (labels T τ S) i (p + 1) ≤
        profile (cappedLCE T S C) (labels T τ S) i p := by
    intro i hi p hp
    rw [Finset.mem_Icc] at hi
    exact CentralStrQ.lemma_8_3 (labels T τ S) (cappedLCE T S C) hA i p hi.1 (by rw [hWlen]; exact hi.2) hp
  have hval : ∀ i ∈ Finset.Icc 1 S.card, ∀ p, 2 * τ ≤ p → p ≤ (strAt (labels T τ S) i).length →
      (profile (cappedLCE T S C) (labels T τ S) i p = 0 →
        sAt T S i + 2 * τ - p =
          SA T (rangeBeg (factor T (sAt T S i + 2 * τ - p) (sAt T S i + 2 * τ)) T + 1) ∧
        PLCP T (sAt T S i + 2 * τ - p) < p) ∧
      (0 < profile (cappedLCE T S C) (labels T τ S) i p →
        ((profile (cappedLCE T S C) (labels T τ S) i p : ℕ) : ℤ) =
          min (C : ℤ) ((PLCP T (sAt T S i + 2 * τ - p) : ℤ) - ((p - 2 * τ : ℕ) : ℤ))) := by
    intro i hi p hp1 hp2
    have hb := hbasic i hi
    obtain ⟨hb1, hb2⟩ := h2 i hi (sAt T S i + 2 * τ - p) (by rw [hown]; omega)
    rw [show 2 * τ + (sAt T S i - (sAt T S i + 2 * τ - p)) = p by omega] at hb1 hb2
    rw [show sAt T S i - (sAt T S i + 2 * τ - p) = p - 2 * τ by omega] at hb2
    constructor
    · intro h0
      by_cases hj : sAt T S i + 2 * τ - p =
          SA T (rangeBeg (factor T (sAt T S i + 2 * τ - p) (sAt T S i + 2 * τ)) T + 1)
      · exact ⟨hj, (hb1 hj).2⟩
      · have := (hb2 hj).2; omega
    · intro hpos
      by_cases hj : sAt T S i + 2 * τ - p =
          SA T (rangeBeg (factor T (sAt T S i + 2 * τ - p) (sAt T S i + 2 * τ)) T + 1)
      · have := (hb1 hj).1; omega
      · exact (hb2 hj).1
  refine ⟨?_, ?_⟩
  ·
    have hbound : ∀ i ∈ Finset.Icc 1 S.card,
        (unaryProfile (cappedLCE T S C) (labels T τ S) (2 * τ) i).length ≤
          (2 * sAt T S i + PLCP T (sAt T S i) + 1 -
            (2 * labelStart T τ S i + PLCP T (labelStart T τ S i))) +
          (if profile (cappedLCE T S C) (labels T τ S) i (strAt (labels T τ S) i).length = 0
            then 2 * τ else 0) := by
      intro i hi
      obtain ⟨ha1, has, hsN, hL⟩ := hbasic i hi
      rw [hU i hi, List.length_cons]
      have hl := length_body (profile (cappedLCE T S C) (labels T τ S) i) (2 * τ)
        (sAt T S i - labelStart T τ S i) (fun p h1 h2 => hmono i hi p (by omega))
      have hxa := mark_add T (sAt T S i - labelStart T τ S i) (labelStart T τ S i) ha1 (by omega)
      rw [show labelStart T τ S i + (sAt T S i - labelStart T τ S i) = sAt T S i by omega] at hxa
      have h0 := hval i hi (2 * τ) le_rfl (by omega)
      rw [show sAt T S i + 2 * τ - 2 * τ = sAt T S i by omega] at h0
      have hq0 : profile (cappedLCE T S C) (labels T τ S) i (2 * τ) ≤ C ∧
          profile (cappedLCE T S C) (labels T τ S) i (2 * τ) ≤ PLCP T (sAt T S i) := by
        rcases Nat.eq_zero_or_pos (profile (cappedLCE T S C) (labels T τ S) i (2 * τ)) with hz | hz
        · rw [hz]; omega
        · have := h0.2 hz
          rw [min_def] at this; split_ifs at this <;> omega
      have hLv := hval i hi (strAt (labels T τ S) i).length (by omega) le_rfl
      rw [hL, show sAt T S i + 2 * τ - (2 * τ + (sAt T S i - labelStart T τ S i)) =
        labelStart T τ S i by omega,
        show 2 * τ + (sAt T S i - labelStart T τ S i) - 2 * τ = sAt T S i - labelStart T τ S i by omega]
        at hLv
      rw [hL]
      split_ifs with hqL
      · have := (hLv.1 hqL).2
        omega
      · have := hLv.2 (Nat.pos_of_ne_zero hqL)
        rw [min_def] at this; split_ifs at this <;> omega
    refine le_trans (Finset.sum_le_sum hbound) ?_
    rw [Finset.sum_add_distrib]
    apply add_le_add
    · have hpd : (↑(Finset.Icc 1 S.card) : Set ℕ).PairwiseDisjoint fun i =>
          Finset.Icc (2 * labelStart T τ S i + PLCP T (labelStart T τ S i))
            (2 * sAt T S i + PLCP T (sAt T S i)) := by
        intro i hi i' hi' hne
        rw [Finset.mem_coe] at hi hi'
        have hd := hdisj i hi i' hi' hne
        obtain ⟨ha1, has, hsN, -⟩ := hbasic i hi
        obtain ⟨ha1', has', hsN', -⟩ := hbasic i' hi'
        have hor : sAt T S i < labelStart T τ S i' ∨ sAt T S i' < labelStart T τ S i := by
          by_contra hc
          push_neg at hc
          rcases le_total (labelStart T τ S i) (labelStart T τ S i') with hle | hle
          · exact Finset.disjoint_left.1 hd ((hown i _).2 ⟨hle, hc.1⟩) ((hown i' _).2 ⟨le_rfl, has'⟩)
          · exact Finset.disjoint_left.1 hd ((hown i _).2 ⟨le_rfl, has⟩) ((hown i' _).2 ⟨hle, hc.2⟩)
        show Disjoint (Finset.Icc _ _) (Finset.Icc _ _)
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rw [Finset.mem_Icc] at hy1 hy2
        rcases hor with h | h
        · have := h94.1 _ _ (by omega) h (by omega); omega
        · have := h94.1 _ _ (by omega) h (by omega); omega
      have hsum : ∑ i ∈ Finset.Icc 1 S.card, (2 * sAt T S i + PLCP T (sAt T S i) + 1 -
            (2 * labelStart T τ S i + PLCP T (labelStart T τ S i))) =
          ((Finset.Icc 1 S.card).biUnion fun i =>
            Finset.Icc (2 * labelStart T τ S i + PLCP T (labelStart T τ S i))
              (2 * sAt T S i + PLCP T (sAt T S i))).card := by
        rw [Finset.card_biUnion hpd]
        apply Finset.sum_congr rfl
        intro i _
        rw [Nat.card_Icc]
      rw [hsum]
      calc _ ≤ (Finset.Icc 1 (2 * T.length)).card := by
            apply Finset.card_le_card
            rw [Finset.biUnion_subset]
            intro i hi
            obtain ⟨ha1, has, hsN, -⟩ := hbasic i hi
            have e1 := h94.2.1 (labelStart T τ S i) ha1 (by omega)
            have e2 := h94.2.1 (sAt T S i) (by omega) (by omega)
            intro y hy
            rw [Finset.mem_Icc] at hy ⊢
            omega
        _ = 2 * T.length := by simp
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      have hinj : Set.InjOn (strAt (labels T τ S)) ↑((Finset.Icc 1 S.card).filter fun i =>
          profile (cappedLCE T S C) (labels T τ S) i (strAt (labels T τ S) i).length = 0) := by
        intro i hi i' hi' he
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi hi'
        have hL := (hbasic i hi.1).2.2.2
        have hL' := (hbasic i' hi'.1).2.2.2
        have hb := hbasic i hi.1
        have hb' := hbasic i' hi'.1
        have k1 := ((hval i hi.1 _ (by omega) le_rfl).1 hi.2).1
        have k2 := ((hval i' hi'.1 _ (by omega) le_rfl).1 hi'.2).1
        rw [hL, show sAt T S i + 2 * τ - (2 * τ + (sAt T S i - labelStart T τ S i)) =
          labelStart T τ S i by omega] at k1
        rw [hL', show sAt T S i' + 2 * τ - (2 * τ + (sAt T S i' - labelStart T τ S i')) =
          labelStart T τ S i' by omega] at k2
        rw [strAt_labels T τ S hi.1, strAt_labels T τ S hi'.1] at he
        have he' := List.reverse_injective he
        have hae : labelStart T τ S i = labelStart T τ S i' := by rw [k1, k2, he']
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj i hi.1 i' hi'.1 hne) ((hown i _).2 ⟨le_rfl, hb.2.1⟩)
          ((hown i' _).2 ⟨hae.ge, by omega⟩)
      rw [← Finset.card_image_of_injOn hinj, Nat.mul_comm]
      apply Nat.mul_le_mul_left
      exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  ·
    intro i hi u v hu huv hv hq
    obtain ⟨ha1, has, hsN, hL⟩ := hbasic i hi
    have hP : ∀ p, u ≤ p → p ≤ v →
        PLCP T (sAt T S i + 2 * τ - p) + 2 * τ = p + profile (cappedLCE T S C) (labels T τ S) i p := by
      intro p h1 h2
      have hq' := hq p (Finset.mem_Icc.2 ⟨h1, h2⟩)
      have := (hval i hi p (by omega) (by omega)).2 hq'.1
      rw [min_def] at this
      split_ifs at this <;> omega
    refine ⟨by have := hP v huv le_rfl; omega, ?_⟩
    have hfac := unary_factor (profile (cappedLCE T S C) (labels T τ S) i) (2 * τ)
      (sAt T S i - labelStart T τ S i) (u - 2 * τ) (v - 2 * τ) (by omega) (by omega)
    rw [hU i hi]
    refine ⟨_, _, hfac.1, hfac.2.1, ?_⟩
    rw [hfac.2.2, show 2 * τ + (u - 2 * τ) = u by omega, show v - 2 * τ - (u - 2 * τ) = v - u by omega]
    have := rev_body T (profile (cappedLCE T S C) (labels T τ S) i) (sAt T S i + 2 * τ) (2 * τ) u hu
      (by omega) (v - u) (by omega) (fun p h1 h2 => hP p h1 (by omega))
    rw [show u + (v - u) = v by omega] at this
    exact this
