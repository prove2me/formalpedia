-- Prove2me | solution 1 for WICanon.claim_3_14
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:08:47.213244+00:00
-- url     : https://prove2.me/submissions/d859d014-e194-4849-ab69-90d20ecf759d

import Mathlib
import Definitions.hex_ea.hex_57.Def_WICanon_Law
import Definitions.hex_ce.hex_11.Def_WICanon_NextBit

set_option autoImplicit false

namespace WICanon.C314Lib
open WICanon QAlgorithms.Complexity

lemma mapLaw_apply (g : Str → Str) (P : Law) (w : Str) :
    mapLaw g P w = ∑ s ∈ P.support, if g s = w then P s else 0 := by
  unfold mapLaw RegevRecon.Law.map RegevRecon.Law.bind RegevRecon.Law.dirac
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

lemma mapLaw_apply' (g : Str → Str) (P : Law) (w : Str) (T : Finset Str) (hT : P.support ⊆ T) :
    mapLaw g P w = ∑ s ∈ T, if g s = w then P s else 0 := by
  rw [mapLaw_apply]
  apply Finset.sum_subset hT
  intro s _ hs
  simp [Finsupp.notMem_support_iff.mp hs]

lemma expect_eq (P : Law) (f : Str → ℝ) : expect P f = ∑ u ∈ P.support, P u * f u := rfl

lemma real_key (A0 A1 B0 B1 : ℝ) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) :
    (A0 + A1) * |A1 / (A0 + A1) - B1 / (B0 + B1)| ≤ |A1 - B1| + |A0 - B0| := by
  rcases eq_or_lt_of_le (add_nonneg hA0 hA1) with hA | hA
  · rw [← hA]; simp; positivity
  rcases eq_or_lt_of_le (add_nonneg hB0 hB1) with hB | hB
  · have hb0 : B0 = 0 := by linarith
    have hb1 : B1 = 0 := by linarith
    subst hb0 hb1
    simp only [add_zero, div_zero, sub_zero, sub_zero]
    rw [abs_of_nonneg (div_nonneg hA1 hA.le), mul_div_cancel₀ _ hA.ne', abs_of_nonneg hA1,
      abs_of_nonneg hA0]
    linarith
  · have e : (A0 + A1) * |A1 / (A0 + A1) - B1 / (B0 + B1)| =
        |(A1 - B1) * B0 - (A0 - B0) * B1| / (B0 + B1) := by
      rw [← abs_of_pos hA, ← abs_mul, abs_of_pos hA, eq_div_iff hB.ne', ← abs_of_pos hB,
        ← abs_mul, abs_of_pos hB]
      congr 1
      field_simp
      ring
    rw [e, div_le_iff₀ hB]
    calc |(A1 - B1) * B0 - (A0 - B0) * B1| ≤ |(A1 - B1) * B0| + |(A0 - B0) * B1| := abs_sub _ _
      _ = |A1 - B1| * B0 + |A0 - B0| * B1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hB0, abs_of_nonneg hB1]
      _ ≤ (|A1 - B1| + |A0 - B0|) * (B0 + B1) := by
          nlinarith [abs_nonneg (A1 - B1), abs_nonneg (A0 - B0)]

lemma take_succ_eq (s : Str) (j : ℕ) (h : j < s.length) :
    s.take (j + 1) = s.take j ++ [s.getD j false] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getElem?_eq_getElem h]

lemma take_succ_iff (s u : Str) (j : ℕ) (h : j < s.length) (hu : u.length = j) (b : Bool) :
    s.take (j + 1) = u ++ [b] ↔ (s.take j = u ∧ s.getD j false = b) := by
  rw [take_succ_eq s j h]
  constructor
  · intro e
    have := List.append_inj' e (by simp)
    exact ⟨this.1, by simpa using this.2⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem main (n : ℕ) (Z0 Z1 : Law) (h0 : IsLawOn Z0 n) (h1 : IsLawOn Z1 n) (ε : ℝ)
    (hsd : SD Z0 Z1 ≤ ε) (j : ℕ) (hj : j < n) :
    expect (prefixLaw Z0 j) (fun u => |condProb Z0 u - condProb Z1 u|) ≤ 2 * ε := by
  classical
  set T := Z0.support ∪ Z1.support with hT
  have hlen : ∀ s ∈ T, s.length = n := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact h0.2 s h
    · exact h1.2 s h
  have hnn0 : ∀ s, 0 ≤ Z0 s := h0.1.1
  have hnn1 : ∀ s, 0 ≤ Z1 s := h1.1.1
  let D : Str → ℝ := fun s => |Z0 s - Z1 s|
  let E : Str → ℝ := fun u => ∑ s ∈ T, if s.take j = u then D s else 0
  -- masses
  let M : Law → Str → Bool → ℝ := fun Z u b =>
    ∑ s ∈ T, if (s.take j = u ∧ s.getD j false = b) then Z s else 0
  have hpre : ∀ (Z : Law), Z.support ⊆ T → ∀ u : Str, u.length = j →
      prefixLaw Z u.length u = M Z u false + M Z u true ∧
      prefixLaw Z (u.length + 1) (u ++ [true]) = M Z u true := by
    intro Z hZ u hu
    constructor
    · unfold prefixLaw
      rw [mapLaw_apply' _ _ _ T hZ, hu, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h1 : s.take j = u <;> cases hb : s.getD j false <;> simp [h1]
    · unfold prefixLaw
      rw [mapLaw_apply' _ _ _ T hZ, hu]
      apply Finset.sum_congr rfl
      intro s hs
      have hl : j < s.length := by rw [hlen s hs]; exact hj
      simp only [take_succ_iff s u j hl hu true]
  have hsub0 : Z0.support ⊆ T := Finset.subset_union_left
  have hsub1 : Z1.support ⊆ T := Finset.subset_union_right
  have hMnn : ∀ Z : Law, (∀ s, 0 ≤ Z s) → ∀ u b, 0 ≤ M Z u b := by
    intro Z hZ u b
    apply Finset.sum_nonneg; intro s _; split_ifs <;> simp [hZ s]
  have hMdiff : ∀ u b, |M Z0 u b - M Z1 u b| ≤
      ∑ s ∈ T, if (s.take j = u ∧ s.getD j false = b) then D s else 0 := by
    intro u b
    simp only [M]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp [D]
  have hsplitE : ∀ u, (∑ s ∈ T, if (s.take j = u ∧ s.getD j false = true) then D s else 0) +
      (∑ s ∈ T, if (s.take j = u ∧ s.getD j false = false) then D s else 0) = E u := by
    intro u
    simp only [E]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _
    by_cases h1 : s.take j = u <;> cases hb : s.getD j false <;> simp [h1]
  have hEnn : ∀ u, 0 ≤ E u := by
    intro u; apply Finset.sum_nonneg; intro s _; split_ifs <;> simp [D]
  -- per-term bound
  have hterm : ∀ u ∈ (prefixLaw Z0 j).support,
      prefixLaw Z0 j u * |condProb Z0 u - condProb Z1 u| ≤ E u := by
    intro u hu
    have hulen : u.length = j := by
      by_contra hne
      apply Finsupp.mem_support_iff.mp hu
      unfold prefixLaw
      rw [mapLaw_apply]
      apply Finset.sum_eq_zero
      intro s hs
      have : (s.take j).length = j := by
        rw [List.length_take, h0.2 s hs]; omega
      rw [if_neg]; intro e; apply hne; rw [← e, this]
    obtain ⟨hA, hA1⟩ := hpre Z0 hsub0 u hulen
    obtain ⟨hB, hB1⟩ := hpre Z1 hsub1 u hulen
    unfold condProb
    rw [hA1, hB1, hA, hB]
    have h := real_key (M Z0 u false) (M Z0 u true) (M Z1 u false) (M Z1 u true)
      (hMnn Z0 hnn0 u false) (hMnn Z0 hnn0 u true) (hMnn Z1 hnn1 u false) (hMnn Z1 hnn1 u true)
    have hpj : prefixLaw Z0 j u = M Z0 u false + M Z0 u true := by rw [← hulen]; exact hA
    rw [hpj]
    refine h.trans ?_
    rw [← hsplitE u]
    exact add_le_add (hMdiff u true) (hMdiff u false)
  rw [expect_eq]
  calc ∑ u ∈ (prefixLaw Z0 j).support, prefixLaw Z0 j u * |condProb Z0 u - condProb Z1 u|
      ≤ ∑ u ∈ (prefixLaw Z0 j).support, E u := Finset.sum_le_sum hterm
    _ ≤ ∑ u ∈ T.image (List.take j), E u := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu
          by_contra hne
          apply Finsupp.mem_support_iff.mp hu
          unfold prefixLaw
          rw [mapLaw_apply]
          apply Finset.sum_eq_zero
          intro s hs
          rw [if_neg]; intro e; apply hne
          exact Finset.mem_image.mpr ⟨s, hsub0 hs, e⟩
        · intro u _ _; exact hEnn u
    _ = ∑ s ∈ T, D s := by
        simp only [E]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_image_of_mem _ hs]
    _ = 2 * SD Z0 Z1 := by simp only [SD, D, hT]; ring
    _ ≤ 2 * ε := by linarith

end WICanon.C314Lib

open WICanon in
theorem solution (n : ℕ) (Z0 Z1 : Law) (h0 : IsLawOn Z0 n) (h1 : IsLawOn Z1 n) (ε : ℝ)
    (hsd : SD Z0 Z1 ≤ ε) (j : ℕ) (hj : j < n) :
    expect (prefixLaw Z0 j) (fun u => |condProb Z0 u - condProb Z1 u|) ≤ 2 * ε :=
  WICanon.C314Lib.main n Z0 Z1 h0 h1 ε hsd j hj
