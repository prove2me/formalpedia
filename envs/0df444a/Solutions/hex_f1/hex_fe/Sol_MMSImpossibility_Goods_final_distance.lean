-- Prove2me | solution 1 for MMSImpossibility.Goods.final_distance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:22:05.967971+00:00
-- url     : https://prove2.me/submissions/540bdf02-926d-464a-a4bc-45c83cb8f781

import Mathlib
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance
import Definitions.hex_6c.hex_4e.Def_MMSImpossibility_Goods_Base
import Theorems.hex_ba.hex_0c.Thm_MMSImpossibility_Goods_exact_aux_weights
import Theorems.hex_30.hex_3b.Thm_MMSImpossibility_Goods_construction_facts
import Theorems.hex_a5.hex_e2.Thm_MMSImpossibility_Goods_label_sets
import Theorems.hex_aa.hex_6d.Thm_MMSImpossibility_Goods_pq_structure
import Theorems.hex_ed.hex_d2.Thm_MMSImpossibility_Goods_eq_4
import Theorems.hex_81.hex_ae.Thm_MMSImpossibility_Goods_eq_5

open MMSImpossibility.Goods

namespace EQAux

theorem mem_iff_contains {n k : ℕ} (B : Finset (Fin (n + 5 * k))) (g : Fin (n + 5 * k)) :
    g ∈ B ↔ Contains B (decode n k g) := by
  constructor
  · intro h; exact ⟨g, h, rfl⟩
  · rintro ⟨g', hg', he⟩
    rwa [← Base.decode_injective n k he]

theorem sum_B {n k : ℕ} (hn : 2 * k + 2 ≤ n) (B : Finset (Fin (n + 5 * k))) (f : Good k → ℝ) :
    ∑ g ∈ B, f (decode n k g) =
      (∑ j : Fin (2 * k), if Contains B (.Z j) then f (.Z j) else 0) +
      (∑ j : Fin (2 * k), if Contains B (.X j) then f (.X j) else 0) +
      (∑ j : Fin (2 * k), if Contains B (.Y j) then f (.Y j) else 0) +
      (∑ h : Fin k, if Contains B (.G h) then f (.G h) else 0) +
      (if Contains B .P then f .P else 0) + (if Contains B .Q then f .Q else 0) +
      ∑ t ∈ Finset.range (n - 2 * k - 2), if Contains B (.D t) then f (.D t) else 0 := by
  rw [← Base.sum_univ_decode n k hn (fun x => if Contains B x then f x else 0)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g => g ∈ B)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun g => g ∉ B)), add_zero]
  · refine Finset.sum_congr rfl fun g hg => ?_
    rw [if_pos ((mem_iff_contains B g).1 hg)]
  · intro g hg
    simp only [Finset.mem_filter] at hg
    rw [if_neg (fun h => hg.2 ((mem_iff_contains B g).2 h))]

/-- In a bundle with exactly one high good `h0`, every high good is `h0`. -/
theorem only_high {n k : ℕ} (B : Finset (Fin (n + 5 * k))) (h1 : highCount B = 1)
    (h0 : Fin (n + 5 * k)) (hh0 : h0 ∈ B) (hh0' : IsHigh (decode n k h0))
    (g : Fin (n + 5 * k)) (hg : g ∈ B) (hg' : IsHigh (decode n k g)) : g = h0 := by
  unfold highCount at h1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have e1 : g ∈ B.filter (fun g => IsHigh (decode n k g)) := Finset.mem_filter.2 ⟨hg, hg'⟩
  have e2 : h0 ∈ B.filter (fun g => IsHigh (decode n k g)) := Finset.mem_filter.2 ⟨hh0, hh0'⟩
  rw [ha, Finset.mem_singleton] at e1 e2
  rw [e1, e2]

theorem not_contains_high {n k : ℕ} (B : Finset (Fin (n + 5 * k))) (h1 : highCount B = 1)
    (h0 : Fin (n + 5 * k)) (hh0 : h0 ∈ B) (hh0' : IsHigh (decode n k h0))
    (x : Good k) (hx : IsHigh x) (hne : x ≠ decode n k h0) : ¬ Contains B x := by
  rintro ⟨g, hg, hgx⟩
  have := only_high B h1 h0 hh0 hh0' g hg (hgx ▸ hx)
  exact hne (by rw [← hgx, this])

theorem card_ite {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ j : α, if P j then (if j ∈ s then (1 : ℝ) else 0) else 0) = (s.filter P).card := by
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ s)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos hj]; split_ifs <;> simp
  · intro j _ hj; rw [if_neg hj]; split_ifs <;> simp

theorem card_ite' {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ j : α, if P j then (1 : ℝ) else 0) = (Finset.univ.filter P).card := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem sum_ite_filter {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (P : α → Prop)
    [DecidablePred P] (f : α → ℝ) :
    (∑ j : α, if P j then (if j ∈ s then f j else 0) else 0) = ∑ j ∈ s.filter P, f j := by
  rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ s)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp [hj]
  · intro j _ hj; simp [hj]

end EQAux

open EQAux in
theorem solution (n : ℕ) (hn : 2 ^ 16 ≤ n) (σ : Fin n → (Fin (kOf n) → Fin 2))
    (hσ : ∀ i, σ i ∈ balancedWords (kOf n)) (hinj : Function.Injective σ)
    (A : Fin (n + 5 * kOf n) → Fin n)
    (hA : ∀ i, mu (kOf n) - ell (kOf n) ≤ valuation n σ i (bundle A i))
    (p q : Fin (n + 5 * kOf n)) (hp : decode n (kOf n) p = Good.P)
    (hq : decode n (kOf n) q = Good.Q) :
    let SP := labelSet (σ (A p))
    let SQ := labelSet (σ (A q))
    let R := Rset SQ (bundle A (A p))
    let d : ℝ := (dCount SQ (bundle A (A q)) : ℝ)
    (((SQ \ SP).card : ℝ) ≤ ((SQ \ R).card : ℝ) + ((R \ SP).card : ℝ)) ∧
    (((SQ \ R).card : ℝ) ≤ 3 * d) ∧
    (((R \ SP).card : ℝ) ≤ d + ell (kOf n)) ∧
    (4 * d + ell (kOf n) ≤ 5 * ell (kOf n)) ∧
    5 * ell (kOf n) = 5 * (kOf n : ℝ) / 24 ∧
    5 * (kOf n : ℝ) / 24 < (kOf n : ℝ) / 4 := by
  intro SP SQ R d
  have hk128 : 128 ≤ kOf n := by
    have h1 : 16 ≤ Nat.clog 2 n := by
      have := Nat.clog_mono_right 2 hn
      rwa [Nat.clog_pow 2 16 (by norm_num)] at this
    simp only [kOf]; omega
  have hkpos : (0 : ℝ) < (kOf n : ℝ) := by exact_mod_cast (by omega : 0 < kOf n)
  obtain ⟨hne, hXY, hFg⟩ := pq_structure n hn σ hσ hinj A hA p q hp hq
  obtain ⟨e4a, e4b⟩ := eq_4 n hn σ hσ hinj A hA p q hp hq
  have e5 := eq_5 n hn σ hσ hinj A hA p q hp hq
  have hcf := construction_facts n hn (σ (A q)) (hσ (A q))
  have hn2 : 2 * kOf n + 2 ≤ n := hcf.2.1
  have hSQ : SQ.card = kOf n := ((label_sets n hn).1 _ (hσ (A q))).1
  have hexP := (exact_aux_weights n hn σ hσ hinj A hA).1 (A p)
  have hexQ := (exact_aux_weights n hn σ hσ hinj A hA).1 (A q)
  set BP := bundle A (A p) with hBP
  set BQ := bundle A (A q) with hBQ
  have hpB : p ∈ BP := (Base.mem_bundle A (A p) p).2 rfl
  have hqB : q ∈ BQ := (Base.mem_bundle A (A q) q).2 rfl
  have hpH : IsHigh (decode n (kOf n) p) := by rw [hp]; trivial
  have hqH : IsHigh (decode n (kOf n) q) := by rw [hq]; trivial
  have hnotP : ∀ x : Good (kOf n), IsHigh x → x ≠ Good.P → ¬ Contains BP x := fun x hx hx' =>
    not_contains_high BP hexP.1 p hpB hpH x hx (by rw [hp]; exact hx')
  have hnotQ : ∀ x : Good (kOf n), IsHigh x → x ≠ Good.Q → ¬ Contains BQ x := fun x hx hx' =>
    not_contains_high BQ hexQ.1 q hqB hqH x hx (by rw [hq]; exact hx')
  have hIS : IQ SQ BQ ⊆ SQ := Finset.filter_subset _ _
  have hIk : (IQ SQ BQ).card ≤ kOf n := by have := Finset.card_le_card hIS; omega
  have hdnat : dCount SQ BQ = kOf n - (IQ SQ BQ).card := rfl
  have hdreal : d = (kOf n : ℝ) - (IQ SQ BQ).card := by
    show ((dCount SQ BQ : ℕ) : ℝ) = _
    rw [hdnat, Nat.cast_sub hIk]
  -- d ≤ ℓ from the correction of B_Q
  have hcorrQ : corrB SQ BQ ≤ -d := by
    have hZ : ∀ j, ¬ Contains BQ (Good.Z j) := fun j => hnotQ _ trivial (by simp)
    have hD : ∀ t, ¬ Contains BQ (Good.D t) := fun t => hnotQ _ trivial (by simp)
    have hP : ¬ Contains BQ Good.P := hnotQ _ trivial (by simp)
    have hQ : Contains BQ Good.Q := ⟨q, hqB, hq⟩
    unfold corrB
    rw [sum_B hn2]
    simp only [hZ, hD, hP, hQ, if_false, if_true, Finset.sum_const_zero, zero_add, add_zero]
    have hX : (∑ j : Fin (2 * kOf n), if Contains BQ (Good.X j) then
        corr SQ (Good.X j : Good (kOf n)) else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      simp only [corr]; split_ifs <;> norm_num
    have hY : (∑ j : Fin (2 * kOf n), if Contains BQ (Good.Y j) then
        corr SQ (Good.Y j : Good (kOf n)) else 0) = (IQ SQ BQ).card := by
      unfold IQ; rw [← card_ite]; simp only [corr]
    have hG : (∑ h : Fin (kOf n), if Contains BQ (Good.G h) then
        corr SQ (Good.G h : Good (kOf n)) else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      simp only [corr]; split_ifs <;> norm_num
    have hQv : corr SQ (Good.Q : Good (kOf n)) = -(kOf n : ℝ) := rfl
    rw [hY, hQv, hdreal]; linarith
  have hdl : d ≤ ell (kOf n) := by
    have := hexQ.2.2.2; linarith
  -- Y-goods in B_P
  set YP := Finset.univ.filter (fun j : Fin (2 * kOf n) => Contains BP (Good.Y j)) with hYP
  have hYPd : YP.card ≤ dCount SQ BQ := by
    have hdisj : Disjoint YP (IQ SQ BQ) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [hYP, Finset.mem_filter, Finset.mem_univ, true_and] at hj1
      simp only [IQ, Finset.mem_filter] at hj2
      obtain ⟨g1, hg1, hd1⟩ := hj1
      obtain ⟨g2, hg2, hd2⟩ := hj2.2
      have : g1 = g2 := Base.decode_injective n (kOf n) (hd1.trans hd2.symm)
      subst this
      rw [hBP, Base.mem_bundle] at hg1
      rw [hBQ, Base.mem_bundle] at hg2
      exact hne (hg1.symm.trans hg2)
    have hsub : YP ∪ IQ SQ BQ ⊆ Fset BP BQ := by
      intro j hj
      have hY : Contains (BP ∪ BQ) (Good.Y j) := by
        rcases Finset.mem_union.1 hj with h | h
        · simp only [hYP, Finset.mem_filter, Finset.mem_univ, true_and] at h
          obtain ⟨g, hg, hgd⟩ := h
          exact ⟨g, Finset.mem_union_left _ hg, hgd⟩
        · simp only [IQ, Finset.mem_filter] at h
          obtain ⟨g, hg, hgd⟩ := h.2
          exact ⟨g, Finset.mem_union_right _ hg, hgd⟩
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hXY j).2 hY, hY⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h1
    rw [hdnat]; omega
  -- |R \ S_P| ≤ d + ℓ from the correction of B_P
  have hRSP : ((R \ SP).card : ℝ) ≤ d + ell (kOf n) := by
    have hZ : ∀ j, ¬ Contains BP (Good.Z j) := fun j => hnotP _ trivial (by simp)
    have hD : ∀ t, ¬ Contains BP (Good.D t) := fun t => hnotP _ trivial (by simp)
    have hQ : ¬ Contains BP Good.Q := hnotP _ trivial (by simp)
    have hc := hexP.2.2.2
    change -ell (kOf n) ≤ corrB SP BP at hc
    unfold corrB at hc
    rw [sum_B hn2] at hc
    simp only [hZ, hD, hQ, if_false, Finset.sum_const_zero, zero_add, add_zero] at hc
    have hPv : (if Contains BP Good.P then corr SP (Good.P : Good (kOf n)) else 0) = 0 := by
      simp [corr]
    rw [hPv, add_zero] at hc
    have hRX : ∀ j ∈ R \ SP, Contains BP (Good.X j) := by
      intro j hj
      simp only [Finset.mem_sdiff, R, Rset, Finset.mem_filter] at hj
      exact hj.1.2
    have hX : (∑ j : Fin (2 * kOf n), if Contains BP (Good.X j) then
        corr SP (Good.X j : Good (kOf n)) else 0) ≤ -((R \ SP).card : ℝ) := by
      have : ((R \ SP).card : ℝ) = ∑ j : Fin (2 * kOf n), if Contains BP (Good.X j) then
          (if j ∈ R \ SP then (1 : ℝ) else 0) else 0 := by
        rw [card_ite, Finset.filter_true_of_mem hRX]
      rw [this, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [corr]
      by_cases hj : j ∈ R \ SP
      · have hjS : j ∉ SP := (Finset.mem_sdiff.1 hj).2
        simp only [hj, hjS, if_true, if_false]; split_ifs <;> norm_num
      · split_ifs <;> simp_all
    have hY : (∑ j : Fin (2 * kOf n), if Contains BP (Good.Y j) then
        corr SP (Good.Y j : Good (kOf n)) else 0) ≤ YP.card := by
      rw [hYP, ← card_ite']
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [corr]; split_ifs <;> norm_num
    have hG : (∑ h : Fin (kOf n), if Contains BP (Good.G h) then
        corr SP (Good.G h : Good (kOf n)) else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      simp only [corr]; split_ifs <;> norm_num
    have hYd : (YP.card : ℝ) ≤ d := by
      show (YP.card : ℝ) ≤ ((dCount SQ BQ : ℕ) : ℝ); exact_mod_cast hYPd
    linarith
  refine ⟨?_, ?_, hRSP, by linarith, by unfold ell; ring, by linarith⟩
  · have hsub : SQ \ SP ⊆ (SQ \ R) ∪ (R \ SP) := by
      intro j hj
      rw [Finset.mem_sdiff] at hj
      by_cases hjR : j ∈ R
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hjR, hj.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hj.1, hjR⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast this
  · have hsub : SQ \ R ⊆ (SQ \ Fset BP BQ) ∪ xLabels BQ := by
      intro j hj
      rw [Finset.mem_sdiff] at hj
      by_cases hjF : j ∈ Fset BP BQ
      · refine Finset.mem_union_right _ ?_
        simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hjF
        obtain ⟨g, hg, hgd⟩ := hjF.1
        rcases Finset.mem_union.1 hg with h | h
        · exact absurd (Finset.mem_filter.2 ⟨hj.1, ⟨g, h, hgd⟩⟩) hj.2
        · simp only [xLabels, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨g, h, hgd⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hj.1, hjF⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have e4a' : (SQ \ Fset BP BQ).card ≤ dCount SQ BQ := e4a
    have e5' : (xLabels BQ).card ≤ 2 * dCount SQ BQ := e5
    have h2 : (SQ \ R).card ≤ 3 * dCount SQ BQ := by omega
    show ((SQ \ R).card : ℝ) ≤ 3 * ((dCount SQ BQ : ℕ) : ℝ)
    exact_mod_cast h2
