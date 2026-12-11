-- Prove2me | solution 1 for GagieRIndex.Locate.sa_lf
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T15:55:29.184397+00:00
-- url     : https://prove2.me/submissions/00a15f90-3bb2-40e1-96a5-40c42de0c70b

import Mathlib
import Definitions.hex_4b.hex_4d.Def_GagieRIndex_Locate_Core

open GagieRIndex.Locate

namespace GagieSaLfSol

lemma suffix_cons (n : ℕ) (T : ℕ → ℕ) (j : ℕ) (hj : j ≤ n) :
    suffix n T j = T j :: suffix n T (j + 1) := by
  unfold suffix
  have h : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
  rw [h, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp]
  congr 1
  omega

lemma sa_lt_of_lt (n : ℕ) (T SA : ℕ → ℕ) (hSA : IsSuffixArray n T SA)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
    suffix n T (SA a) < suffix n T (SA b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · exact List.lt_trans (ih h (by omega)) (hSA.2.2 b (by omega) (by omega))
    · subst h; exact hSA.2.2 a ha (by omega)

lemma sa_lt_iff (n : ℕ) (T SA : ℕ → ℕ) (hSA : IsSuffixArray n T SA)
    (a b : ℕ) (ha : 1 ≤ a) (ha' : a ≤ n) (hb : 1 ≤ b) (hb' : b ≤ n) :
    suffix n T (SA a) < suffix n T (SA b) ↔ a < b := by
  constructor
  · intro h
    by_contra hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with h' | h'
    · exact List.lt_asymm h (sa_lt_of_lt n T SA hSA b a hb h' ha')
    · subst h'; exact List.lt_irrefl _ h
  · intro h; exact sa_lt_of_lt n T SA hSA a b ha h hb'

lemma sa_surj (n : ℕ) (T SA : ℕ → ℕ) (hSA : IsSuffixArray n T SA)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n) : ∃ q, 1 ≤ q ∧ q ≤ n ∧ SA q = i := by
  have hsub : (Finset.Icc 1 n).image SA ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_Icc] at hx ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    exact hSA.1 a ha.1 ha.2
  have hcard : ((Finset.Icc 1 n).image SA).card = (Finset.Icc 1 n).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact hSA.2.1 (by simpa using hx) (by simpa using hy) hxy
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have : i ∈ (Finset.Icc 1 n).image SA := by rw [heq]; simp [hi, hi']
  simp only [Finset.mem_image, Finset.mem_Icc] at this
  obtain ⟨a, ha, h⟩ := this
  exact ⟨a, ha.1, ha.2, h⟩

lemma rk_SA (n : ℕ) (T SA : ℕ → ℕ) (hSA : IsSuffixArray n T SA)
    (q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ n) :
    ((Finset.Icc 1 n).filter (fun j => suffix n T j < suffix n T (SA q))).card = q - 1 := by
  have : (Finset.Icc 1 n).filter (fun j => suffix n T j < suffix n T (SA q)) =
      (Finset.Ico 1 q).image SA := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨hj, hlt⟩
      obtain ⟨a, ha1, ha2, rfl⟩ := sa_surj n T SA hSA j hj.1 hj.2
      exact ⟨a, ⟨ha1, (sa_lt_iff n T SA hSA a q ha1 ha2 hq hq').mp hlt⟩, rfl⟩
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      exact ⟨hSA.1 a ha1 (by omega),
        (sa_lt_iff n T SA hSA a q ha1 (by omega) hq hq').mpr ha2⟩
  rw [this, Finset.card_image_of_injOn]
  · simp
  · intro x hx y hy hxy
    simp only [Finset.coe_Ico, Set.mem_Ico] at hx hy
    exact hSA.2.1 (show x ∈ Set.Icc 1 n by constructor <;> omega)
      (show y ∈ Set.Icc 1 n by constructor <;> omega) hxy

lemma bwt_eq (n : ℕ) (T SA : ℕ → ℕ) (q : ℕ) : bwt n T SA q = T (textPos n SA q) := by
  unfold bwt textPos; split_ifs <;> rfl

lemma textPos_count (n : ℕ) (T SA : ℕ → ℕ) (hSA : IsSuffixArray n T SA) (P : ℕ → Prop)
    [DecidablePred P] :
    ((Finset.Icc 1 n).filter (fun q => P (textPos n SA q))).card =
      ((Finset.Icc 1 n).filter P).card := by
  apply Finset.card_bij (fun q _ => textPos n SA q)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    have h1 := hSA.1 q hq.1.1 hq.1.2
    refine ⟨?_, hq.2⟩
    unfold textPos; split_ifs <;> omega
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    have h1 := hSA.1 a ha.1.1 ha.1.2
    have h2 := hSA.1 b hb.1.1 hb.1.2
    apply hSA.2.1 (show a ∈ Set.Icc 1 n from ha.1) (show b ∈ Set.Icc 1 n from hb.1)
    unfold textPos at hab
    split_ifs at hab <;> omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    by_cases hjn : j = n
    · obtain ⟨q, hq1, hq2, hq⟩ := sa_surj n T SA hSA 1 le_rfl (by omega)
      refine ⟨q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hq1, hq2⟩, ?_⟩
        unfold textPos; rw [if_pos hq]; rw [← hjn]; exact hj.2
      · unfold textPos; rw [if_pos hq, hjn]
    · obtain ⟨q, hq1, hq2, hq⟩ := sa_surj n T SA hSA (j + 1) (by omega) (by omega)
      have ht : textPos n SA q = j := by
        unfold textPos; rw [if_neg (by omega), hq]; omega
      refine ⟨q, ?_, ht⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hq1, hq2⟩, by rw [ht]; exact hj.2⟩

end GagieSaLfSol

open GagieSaLfSol in
theorem solution (n σ : ℕ) (T SA : ℕ → ℕ)
    (hT : IsText n σ T) (hSA : IsSuffixArray n T SA)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    1 ≤ LF n T SA p ∧ LF n T SA p ≤ n ∧
      (1 < SA p → SA (LF n T SA p) = SA p - 1) := by
  have hrank_pos : 1 ≤ rank n T SA p := by
    unfold rank
    apply Finset.card_pos.mpr
    exact ⟨p, by simp [hp1]⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold LF; omega
  · unfold LF Ccount
    have h1 : rank n T SA p ≤
        ((Finset.Icc 1 n).filter (fun q => bwt n T SA q = bwt n T SA p)).card := by
      unfold rank
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
    have h2 : ((Finset.Icc 1 n).filter (fun q => bwt n T SA q < bwt n T SA p)).card +
        ((Finset.Icc 1 n).filter (fun q => bwt n T SA q = bwt n T SA p)).card ≤ n := by
      rw [← Finset.card_union_of_disjoint]
      · calc _ ≤ (Finset.Icc 1 n).card := by
              apply Finset.card_le_card
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter] at hx
              rcases hx with h | h <;> exact h.1
          _ = n := by simp
      · rw [Finset.disjoint_filter]
        intro x _ h1 h2; omega
    omega
  · intro hi
    set i := SA p with hi_def
    have hSAp := hSA.1 p hp1 hpn
    have hin : i ≤ n := hSAp.2
    set c := T (i - 1) with hc
    have hc1 : c ≠ 1 := hT.2.2.2 (i - 1) (by omega) (by omega)
    have hbwtp : bwt n T SA p = c := by
      unfold bwt; rw [if_neg (by omega)]
    obtain ⟨q0, hq01, hq0n, hq0⟩ := sa_surj n T SA hSA (i - 1) (by omega) (by omega)
    have hrk := rk_SA n T SA hSA q0 hq01 hq0n
    rw [hq0, suffix_cons n T (i - 1) (by omega),
      show i - 1 + 1 = i by omega] at hrk
    -- split the count
    have hsplit : (Finset.Icc 1 n).filter (fun j => suffix n T j < c :: suffix n T i) =
        (Finset.Icc 1 n).filter (fun j => T j < c) ∪
          (Finset.Icc 1 n).filter (fun j => T j = c ∧ suffix n T (j + 1) < suffix n T i) := by
      rw [← Finset.filter_or]
      apply Finset.filter_congr
      intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [suffix_cons n T j hj.2, List.cons_lt_cons_iff]
    have hdisj : Disjoint ((Finset.Icc 1 n).filter (fun j => T j < c))
        ((Finset.Icc 1 n).filter (fun j => T j = c ∧ suffix n T (j + 1) < suffix n T i)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj] at hrk
    -- Ccount
    have hC : Ccount n T SA c = ((Finset.Icc 1 n).filter (fun j => T j < c)).card := by
      unfold Ccount
      simp only [bwt_eq]
      exact textPos_count n T SA hSA (fun j => T j < c)
    -- rank
    have hR : rank n T SA p = ((Finset.Icc 1 n).filter
        (fun j => T j = c ∧ suffix n T (j + 1) < suffix n T i)).card + 1 := by
      have e1 : (Finset.Icc 1 n).filter
          (fun q => T (textPos n SA q) = c ∧ suffix n T (textPos n SA q + 1) < suffix n T i) =
          (Finset.Icc 1 n).filter (fun q => bwt n T SA q = c ∧ q < p) := by
        apply Finset.filter_congr
        intro q hq
        simp only [Finset.mem_Icc] at hq
        rw [← bwt_eq n T SA q]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          have hq1 : SA q ≠ 1 := by
            intro h; unfold bwt at h1; rw [if_pos h] at h1; exact hc1 (h1 ▸ hT.2.2.1)
          have hSAq := hSA.1 q hq.1 hq.2
          have : textPos n SA q + 1 = SA q := by unfold textPos; rw [if_neg hq1]; omega
          rw [this] at h2
          exact (sa_lt_iff n T SA hSA q p hq.1 hq.2 hp1 hpn).mp h2
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          have hq1 : SA q ≠ 1 := by
            intro h; unfold bwt at h1; rw [if_pos h] at h1; exact hc1 (h1 ▸ hT.2.2.1)
          have hSAq := hSA.1 q hq.1 hq.2
          have : textPos n SA q + 1 = SA q := by unfold textPos; rw [if_neg hq1]; omega
          rw [this]
          exact (sa_lt_iff n T SA hSA q p hq.1 hq.2 hp1 hpn).mpr h2
      have e2 := textPos_count n T SA hSA
        (fun j => T j = c ∧ suffix n T (j + 1) < suffix n T i)
      rw [e1] at e2
      rw [← e2]
      unfold rank
      rw [hbwtp]
      have e3 : (Finset.Icc 1 p).filter (fun q => bwt n T SA q = c) =
          insert p ((Finset.Icc 1 n).filter (fun q => bwt n T SA q = c ∧ q < p)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases Nat.lt_or_eq_of_le h2 with h | h
          · exact Or.inr ⟨⟨h1, by omega⟩, h3, h⟩
          · exact Or.inl h
        · rintro (h | ⟨⟨h1, _⟩, h3, h4⟩)
          · subst h; exact ⟨⟨hp1, le_rfl⟩, hbwtp⟩
          · exact ⟨⟨h1, by omega⟩, h3⟩
      rw [e3, Finset.card_insert_of_notMem]
      simp
    have hLF : LF n T SA p = q0 := by
      unfold LF
      rw [hbwtp, hC, hR]
      omega
    rw [hLF, hq0]
