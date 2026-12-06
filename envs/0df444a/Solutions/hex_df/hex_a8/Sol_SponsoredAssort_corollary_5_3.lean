-- Prove2me | solution 1 for SponsoredAssort.corollary_5_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:09:50.783514+00:00
-- url     : https://prove2.me/submissions/1b4abbc2-7376-4f11-a477-211e4c7941df

import Mathlib
import Definitions.hex_07.hex_1a.Def_SponsoredAssort_IsIC
import Definitions.hex_92.hex_5a.Def_SponsoredAssort_IsIR
import Definitions.hex_95.hex_01.Def_SponsoredAssort_IsBestSelector
import Definitions.hex_3a.hex_67.Def_SponsoredAssort_partitionMech
import Definitions.hex_29.hex_75.Def_SponsoredAssort_nested

open scoped NNReal

namespace SponsoredAssort

/-- `1 + ∑_{j ∈ U \ {i}} vⱼ`. -/
noncomputable def c53A {n : ℕ} (v : Attr n) (i : Fin n) (U : Finset (Fin n)) : ℝ :=
  1 + ∑ j ∈ U.erase i, (v j : ℝ)

lemma c53_mem_nested {n k : ℕ} {a b : Fin n} :
    b ∈ (nested n k).part a ↔ (a = b ∨ ((a : ℕ) < k ∧ (b : ℕ) < k)) := by
  classical
  unfold nested
  exact Finpartition.mem_part_ofSetoid_iff_rel

lemma c53_oth_pos {n : ℕ} (v : Attr n) (i : Fin n) (U : Finset (Fin n)) :
    1 ≤ c53A v i U := by
  unfold c53A
  have : (0 : ℝ) ≤ ∑ j ∈ U.erase i, (v j : ℝ) := Finset.sum_nonneg fun j _ => NNReal.coe_nonneg _
  linarith

lemma c53_cp {n : ℕ} (U : Finset (Fin n)) (v : Attr n) (i : Fin n) (h : i ∈ U) (x : ℝ≥0) :
    choiceProb U (Function.update v i x) i = (x : ℝ) / (x + c53A v i U) := by
  have e : ∑ j ∈ U.erase i, ((Function.update v i x j : ℝ≥0) : ℝ) = ∑ j ∈ U.erase i, (v j : ℝ) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [choiceProb, c53A, h, if_true, Function.update_self]
  rw [← Finset.add_sum_erase U _ h, Function.update_self, e]
  ring_nf

lemma c53_welfare {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n)) (w : Attr n) :
    welfare r S w = (∑ j ∈ S, r j * (w j : ℝ)) / (1 + ∑ j ∈ S, (w j : ℝ)) := by
  unfold welfare choiceProb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [if_pos hj]
  ring

lemma c53_welfare_update {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n)) (v : Attr n) (i : Fin n)
    (hi : i ∈ S) (y : ℝ≥0) :
    welfare r S (Function.update v i y) =
      (r i * y + ∑ j ∈ S.erase i, r j * (v j : ℝ)) / (y + c53A v i S) := by
  have e1 : ∑ j ∈ S.erase i, r j * ((Function.update v i y j : ℝ≥0) : ℝ) =
      ∑ j ∈ S.erase i, r j * (v j : ℝ) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have e2 : ∑ j ∈ S.erase i, ((Function.update v i y j : ℝ≥0) : ℝ) = ∑ j ∈ S.erase i, (v j : ℝ) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [c53_welfare, ← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase S _ hi,
    Function.update_self, e1, e2]
  unfold c53A
  ring_nf

lemma c53_welfare_notmem {n : ℕ} (r : Fin n → ℝ) (T : Finset (Fin n)) (v : Attr n) (i : Fin n)
    (hi : i ∉ T) (y : ℝ≥0) : welfare r T (Function.update v i y) = welfare r T v := by
  have h : ∀ j ∈ T, Function.update v i y j = v j := fun j hj =>
    Function.update_of_ne (by rintro rfl; exact hi hj) _ _
  have e1 : ∑ j ∈ T, r j * ((Function.update v i y j : ℝ≥0) : ℝ) = ∑ j ∈ T, r j * (v j : ℝ) :=
    Finset.sum_congr rfl fun j hj => by rw [h j hj]
  have e2 : ∑ j ∈ T, ((Function.update v i y j : ℝ≥0) : ℝ) = ∑ j ∈ T, (v j : ℝ) :=
    Finset.sum_congr rfl fun j hj => by rw [h j hj]
  rw [c53_welfare, c53_welfare, e1, e2]

lemma c53_real (ri N a y z : ℝ) (ha : 0 < a) (hy : 0 ≤ y) (hyz : y < z) :
    (N < ri * a → (ri * y + N) / (y + a) < (ri * z + N) / (z + a)) ∧
      (ri * a ≤ N → ri ≤ (ri * z + N) / (z + a)) := by
  constructor
  · intro h
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (sub_pos.2 hyz) (sub_pos.2 h)]
  · intro h
    rw [le_div_iff₀ (by linarith)]
    nlinarith

lemma c53_upset {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hanti : Antitone r) (k : ℕ)
    (S : Attr n → Finset (Fin n)) (hS : IsBestSelector r (nested n k) S) (v : Attr n)
    (i : Fin n) (y z : ℝ≥0) (hy : S (Function.update v i y) = (nested n k).part i)
    (hyz : y < z) : S (Function.update v i z) = (nested n k).part i := by
  set P := nested n k with hP
  have hiP : i ∈ P.part i := c53_mem_nested.2 (Or.inl rfl)
  by_contra hne
  obtain ⟨hTm, hTmax⟩ := hS (Function.update v i z)
  set T := S (Function.update v i z) with hT
  have hiT : i ∉ T := fun h => hne (P.part_eq_of_mem hTm h).symm
  have h1 := hTmax (P.part i) (P.part_mem.2 (Finset.mem_univ i))
  have h2 := (hS (Function.update v i y)).2 T hTm
  rw [hy] at h2
  rw [c53_welfare_notmem r T v i hiT] at h1 h2
  rw [c53_welfare_update r _ v i hiP] at h1 h2
  have ha : 0 < c53A v i (P.part i) := lt_of_lt_of_le one_pos (c53_oth_pos v i _)
  obtain ⟨hA, hB⟩ := c53_real (r i) (∑ j ∈ (P.part i).erase i, r j * (v j : ℝ))
    (c53A v i (P.part i)) y z ha y.2 hyz
  by_cases hc : ∑ j ∈ (P.part i).erase i, r j * (v j : ℝ) < r i * c53A v i (P.part i)
  · linarith [hA hc]
  · replace hc := not_lt.1 hc
    have hik : (i : ℕ) < k := by
      by_contra hik
      have hpi : P.part i = {i} := by
        ext b
        rw [c53_mem_nested, Finset.mem_singleton]
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact h.symm
          · exact absurd h hik
        · rintro rfl; exact Or.inl rfl
      rw [hpi] at hc
      simp [c53A] at hc
      linarith [hr i]
    obtain ⟨j, hj⟩ := P.nonempty_of_mem_parts hTm
    have hjT : P.part j = T := P.part_eq_of_mem hTm hj
    have hkj : k ≤ (j : ℕ) := by
      by_contra hkj
      apply hiT
      rw [← hjT, c53_mem_nested]
      exact Or.inr ⟨by omega, hik⟩
    have hTj : T = {j} := by
      rw [← hjT]
      ext b
      rw [c53_mem_nested, Finset.mem_singleton]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact h.symm
        · omega
      · rintro rfl; exact Or.inl rfl
    have hrj : r j ≤ r i := hanti (Fin.le_iff_val_le_val.2 (by omega))
    have hWT : welfare r T v < r j := by
      rw [hTj]
      simp only [welfare, choiceProb, Finset.sum_singleton, Finset.mem_singleton, if_true]
      have hx : (0 : ℝ) ≤ v j := (v j).2
      rw [← sub_pos]
      have : r j - r j * ((v j : ℝ) / (1 + v j)) = r j / (1 + v j) := by
        field_simp
        ring
      rw [this]
      exact div_pos (hr j) (by linarith)
    linarith [hB hc]

end SponsoredAssort

open SponsoredAssort in
theorem solution {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hanti : Antitone r) (k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (S : Attr n → Finset (Fin n))
    (hS : IsBestSelector r (nested n k) S) :
    IsIC r (partitionMech r (nested n k) S) ∧ IsIR r (partitionMech r (nested n k) S) ∧
      ∀ v i, 0 ≤ (partitionMech r (nested n k) S).pay v i := by
  set P := nested n k with hP
  have hmem : ∀ v i, i ∈ S v ↔ S v = P.part i := fun v i =>
    ⟨fun h => (P.part_eq_of_mem (hS v).1 h).symm,
      fun h => h ▸ c53_mem_nested.2 (Or.inl rfl)⟩
  have hiP : ∀ i, i ∈ P.part i := fun i => c53_mem_nested.2 (Or.inl rfl)
  have hthr : ∀ (v : Attr n) i (y : ℝ≥0),
      threshold P S i (Function.update v i y) = threshold P S i v := by
    intro v i y
    unfold threshold
    simp only [Function.update_idem]
  -- utility at report `y` with true profile `v`
  have hU : ∀ i (v : Attr n) (y : ℝ≥0), utility r (partitionMech r P S) i y v =
      if S (Function.update v i y) = P.part i then
        r i * ((v i : ℝ) / (v i + c53A v i (P.part i)) -
          (threshold P S i v : ℝ) / (threshold P S i v + c53A v i (P.part i)))
      else 0 := by
    intro i v y
    simp only [utility, partitionMech, hmem, Function.update_idem, hthr]
    split_ifs with h
    · rw [h, c53_cp _ v i (hiP i)]
      have := c53_cp (P.part i) v i (hiP i) (v i)
      rw [Function.update_eq_self] at this
      rw [this]
      ring
    · have : i ∉ S (Function.update v i y) := fun h' => h ((hmem _ i).1 h')
      simp [choiceProb, this]
  have hmono : ∀ (a x x' : ℝ), 0 < a → 0 ≤ x → x ≤ x' → x / (x + a) ≤ x' / (x' + a) := by
    intro a x x' ha hx hxx'
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hA : ∀ (v : Attr n) i, 0 < c53A v i (P.part i) := fun v i =>
    lt_of_lt_of_le one_pos (c53_oth_pos v i _)
  have hIR : IsIR r (partitionMech r P S) := by
    intro i v
    rw [hU, Function.update_eq_self]
    split_ifs with h
    · have ht : threshold P S i v ≤ v i :=
        csInf_le (OrderBot.bddBelow _) (by
          show S (Function.update v i (v i)) = P.part i
          rw [Function.update_eq_self, h])
      exact mul_nonneg (hr i).le (sub_nonneg.2
        (hmono _ _ _ (hA v i) (threshold P S i v).2 (NNReal.coe_le_coe.2 ht)))
    · exact le_rfl
  refine ⟨?_, hIR, ?_⟩
  · intro i v y
    have h0 := hIR i v
    rw [hU] at h0 ⊢
    rw [hU, Function.update_eq_self] at *
    by_cases hy : S (Function.update v i y) = P.part i
    · rw [if_pos hy]
      by_cases hv : S v = P.part i
      · rw [if_pos hv]
      · rw [if_neg hv]
        have ht : v i ≤ threshold P S i v := by
          refine le_csInf ⟨y, hy⟩ fun b hb => ?_
          by_contra hlt
          apply hv
          have := c53_upset r hr hanti k S hS v i b (v i) hb (not_le.1 hlt)
          rwa [Function.update_eq_self] at this
        exact mul_nonpos_of_nonneg_of_nonpos (hr i).le (sub_nonpos.2
          (hmono _ _ _ (hA v i) (v i).2 (NNReal.coe_le_coe.2 ht)))
    · rw [if_neg hy]
      exact h0
  · intro v i
    simp only [partitionMech]
    split_ifs
    · exact mul_nonneg (hr i).le (by
        unfold choiceProb
        split_ifs
        · exact div_nonneg (NNReal.coe_nonneg _)
            (by have := Finset.sum_nonneg fun j (_ : j ∈ P.part i) =>
                  NNReal.coe_nonneg (Function.update v i (threshold P S i v) j)
                linarith)
        · exact le_rfl)
    · exact le_rfl
