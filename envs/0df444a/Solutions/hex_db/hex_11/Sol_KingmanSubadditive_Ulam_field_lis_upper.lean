-- Prove2me | solution 1 for KingmanSubadditive.Ulam.field_lis_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:07.183659+00:00
-- url     : https://prove2.me/submissions/562366e2-81a1-4855-9c89-533ea60662ee

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField
import Theorems.hex_1d.hex_58.Thm_KingmanSubadditive_Ulam_field_good_sum

open KingmanSubadditive.Ulam

namespace FLUaux

lemma weight_nonneg {W : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : GridConfig W) :
    0 ≤ fieldWeight p ω := by
  unfold fieldWeight
  apply Finset.prod_nonneg
  intro c _
  split_ifs <;> linarith

lemma exp_prod {W : ℕ} (p : ℝ) (f : Fin W × Fin W → Bool → ℝ) :
    fieldExp W p (fun ω => ∏ c, f c (ω c)) = ∏ c, (p * f c true + (1 - p) * f c false) := by
  unfold fieldExp fieldWeight
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun c (b : Bool) => (if b then p else 1 - p) * f c b)]
  apply Finset.prod_congr rfl; intro c _; simp [Fintype.sum_bool]

lemma exp_add {W : ℕ} (p : ℝ) (F G : GridConfig W → ℝ) :
    fieldExp W p (fun ω => F ω + G ω) = fieldExp W p F + fieldExp W p G := by
  unfold fieldExp; rw [← Finset.sum_add_distrib]; congr 1; funext ω; ring

lemma exp_const_mul {W : ℕ} (p a : ℝ) (F : GridConfig W → ℝ) :
    fieldExp W p (fun ω => a * F ω) = a * fieldExp W p F := by
  unfold fieldExp; rw [Finset.mul_sum]; congr 1; funext ω; ring

lemma exp_sum {W : ℕ} {ι : Type*} (s : Finset ι) (p : ℝ) (F : ι → GridConfig W → ℝ) :
    fieldExp W p (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, fieldExp W p (F i) := by
  unfold fieldExp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

lemma exp_mono {W : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F G : GridConfig W → ℝ)
    (h : ∀ ω, F ω ≤ G ω) : fieldExp W p F ≤ fieldExp W p G := by
  unfold fieldExp; apply Finset.sum_le_sum; intro ω _
  exact mul_le_mul_of_nonneg_left (h ω) (weight_nonneg p hp0 hp1 ω)

lemma exp_one {W : ℕ} (p : ℝ) : fieldExp W p (fun _ => 1) = 1 := by
  have h := exp_prod (W := W) p (fun _ _ => (1 : ℝ))
  simpa using h

lemma exp_occ {W : ℕ} (p : ℝ) (S : Finset (Fin W × Fin W)) :
    fieldExp W p (fun ω => if ∀ x ∈ S, ω x = true then 1 else 0) = p ^ S.card := by
  have h := exp_prod (W := W) p (fun c b => if c ∈ S then (if b then 1 else 0) else 1)
  have e1 : (fun ω : GridConfig W => ∏ c, (if c ∈ S then (if ω c = true then (1 : ℝ) else 0) else 1))
      = fun ω => if ∀ x ∈ S, ω x = true then 1 else 0 := by
    funext ω
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_boole]
    by_cases hh : ∀ x ∈ S, ω x = true <;> simp [hh]
  have e2 : ∏ c : Fin W × Fin W, (p * (if c ∈ S then (if true = true then (1 : ℝ) else 0) else 1)
      + (1 - p) * (if c ∈ S then (if false = true then (1 : ℝ) else 0) else 1))
      = ∏ c : Fin W × Fin W, (if c ∈ S then p else 1) := by
    apply Finset.prod_congr rfl; intro c _; split_ifs <;> simp_all
  rw [← e1, h, e2, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma numOcc_eq {W : ℕ} (ω : GridConfig W) :
    (numOcc ω : ℝ) = ∑ c, (if ω c = true then (1 : ℝ) else 0) := by
  unfold numOcc; rw [Finset.card_filter]; push_cast; rfl

lemma exp_numOcc {W : ℕ} (p : ℝ) : fieldExp W p (fun ω => (numOcc ω : ℝ)) = p * (W : ℝ) ^ 2 := by
  simp_rw [numOcc_eq]
  rw [exp_sum]
  have : ∀ c : Fin W × Fin W, fieldExp W p (fun ω => if ω c = true then (1 : ℝ) else 0) = p := by
    intro c
    have h := exp_occ (W := W) p {c}
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at h
    exact h
  simp_rw [this]
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring

lemma exp_sqrt_le {W : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : GridConfig W → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) :
    fieldExp W p (fun ω => Real.sqrt (X ω)) ≤ Real.sqrt (fieldExp W p X) := by
  have hnn : 0 ≤ fieldExp W p (fun ω => Real.sqrt (X ω)) := by
    unfold fieldExp; apply Finset.sum_nonneg; intro ω _
    exact mul_nonneg (weight_nonneg p hp0 hp1 ω) (Real.sqrt_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω : GridConfig W => Real.sqrt (fieldWeight p ω))
    (fun ω => Real.sqrt (fieldWeight p ω) * Real.sqrt (X ω))
  have e1 : ∀ ω : GridConfig W, Real.sqrt (fieldWeight p ω) *
      (Real.sqrt (fieldWeight p ω) * Real.sqrt (X ω)) = fieldWeight p ω * Real.sqrt (X ω) := by
    intro ω; rw [← mul_assoc, Real.mul_self_sqrt (weight_nonneg p hp0 hp1 ω)]
  have e2 : ∀ ω : GridConfig W, Real.sqrt (fieldWeight p ω) ^ 2 = fieldWeight p ω := by
    intro ω; rw [Real.sq_sqrt (weight_nonneg p hp0 hp1 ω)]
  have e3 : ∀ ω : GridConfig W, (Real.sqrt (fieldWeight p ω) * Real.sqrt (X ω)) ^ 2
      = fieldWeight p ω * X ω := by
    intro ω; rw [mul_pow, Real.sq_sqrt (weight_nonneg p hp0 hp1 ω), Real.sq_sqrt (hX ω)]
  simp_rw [e1, e2, e3] at hcs
  have h1 : ∑ ω : GridConfig W, fieldWeight p ω = 1 := by
    have := exp_one (W := W) p; unfold fieldExp at this; simpa using this
  rw [h1, one_mul] at hcs
  unfold fieldExp at hnn ⊢
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hcs

lemma fieldLIS_le_numOcc {W : ℕ} (ω : GridConfig W) : fieldLIS ω ≤ numOcc ω := by
  unfold fieldLIS numOcc
  apply Finset.sup_le
  intro T hT
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hT.1 c hc

lemma card_row_pairs (W : ℕ) : ((Finset.univ : Finset ((Fin W × Fin W) × (Fin W × Fin W))).filter
    (fun q => q.1.1 = q.2.1)).card = W ^ 3 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have : ∀ x x2 : Fin W, (∑ _x3 : Fin W, if x = x2 then 1 else 0) = if x = x2 then W else 0 := by
    intro x x2; split_ifs <;> simp
  simp only [this]
  rw [Finset.sum_comm]
  simp
  ring

lemma card_col_pairs (W : ℕ) : ((Finset.univ : Finset ((Fin W × Fin W) × (Fin W × Fin W))).filter
    (fun q => q.1.2 = q.2.2)).card = W ^ 3 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- ordered pairs of distinct cells sharing a row or a column -/
def badPairs (W : ℕ) : Finset ((Fin W × Fin W) × (Fin W × Fin W)) :=
  Finset.univ.filter (fun q => q.1 ≠ q.2 ∧ (q.1.1 = q.2.1 ∨ q.1.2 = q.2.2))

lemma card_badPairs (W : ℕ) : ((badPairs W).card : ℝ) ≤ 2 * (W : ℝ) ^ 3 := by
  have hsub : badPairs W ⊆ (Finset.univ.filter (fun q : (Fin W × Fin W) × (Fin W × Fin W) =>
      q.1.1 = q.2.1)) ∪ (Finset.univ.filter (fun q : (Fin W × Fin W) × (Fin W × Fin W) =>
      q.1.2 = q.2.2)) := by
    intro q hq
    simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hq.2
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [card_row_pairs, card_col_pairs] at h
  have : ((badPairs W).card : ℝ) ≤ ((W ^ 3 + W ^ 3 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this; linarith

lemma pow_card_triple_le {W : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c q1 q2 : Fin W × Fin W) (hq : q1 ≠ q2) :
    p ^ ({c, q1, q2} : Finset (Fin W × Fin W)).card ≤
      (if c = q1 then p ^ 2 else 0) + (if c = q2 then p ^ 2 else 0) + p ^ 3 := by
  have hp3 : 0 ≤ p ^ 3 := by positivity
  have hp2 : 0 ≤ p ^ 2 := by positivity
  by_cases h1 : c = q1
  · subst h1
    have : ({c, c, q2} : Finset (Fin W × Fin W)) = {c, q2} := by simp
    rw [this, Finset.card_pair hq, if_pos rfl]
    split_ifs <;> linarith
  · by_cases h2 : c = q2
    · subst h2
      have : ({c, q1, c} : Finset (Fin W × Fin W)) = {c, q1} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [this, Finset.card_pair (Ne.symm hq), if_neg h1, if_pos rfl]
      linarith
    · have hc : c ∉ ({q1, q2} : Finset (Fin W × Fin W)) := by simp [h1, h2]
      rw [Finset.card_insert_of_notMem hc, Finset.card_pair hq, if_neg h1, if_neg h2]
      norm_num

lemma sum_triple_le {W : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (q1 q2 : Fin W × Fin W) (hq : q1 ≠ q2) :
    ∑ c : Fin W × Fin W, p ^ ({c, q1, q2} : Finset (Fin W × Fin W)).card ≤
      2 * p ^ 2 + (W : ℝ) ^ 2 * p ^ 3 := by
  calc ∑ c : Fin W × Fin W, p ^ ({c, q1, q2} : Finset (Fin W × Fin W)).card
      ≤ ∑ c : Fin W × Fin W, ((if c = q1 then p ^ 2 else 0) + (if c = q2 then p ^ 2 else 0) + p ^ 3) :=
        Finset.sum_le_sum (fun c _ => pow_card_triple_le p hp0 hp1 c q1 q2 hq)
    _ = 2 * p ^ 2 + (W : ℝ) ^ 2 * p ^ 3 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq', Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        ring

/-- the bad-pair counting variable -/
noncomputable def Ybad {W : ℕ} (ω : GridConfig W) : ℝ :=
  ∑ q ∈ badPairs W, ∑ c : Fin W × Fin W,
    (if ∀ x ∈ ({c, q.1, q.2} : Finset (Fin W × Fin W)), ω x = true then (1 : ℝ) else 0)

lemma bad_pointwise {W : ℕ} (ω : GridConfig W) :
    (if IsGoodConfig ω then (0 : ℝ) else (fieldLIS ω : ℝ)) ≤ Ybad ω := by
  have hnn : ∀ q ∈ badPairs W, 0 ≤ ∑ c : Fin W × Fin W,
      (if ∀ x ∈ ({c, q.1, q.2} : Finset (Fin W × Fin W)), ω x = true then (1 : ℝ) else 0) := by
    intro q _; apply Finset.sum_nonneg; intro c _; split_ifs <;> norm_num
  split_ifs with hg
  · exact Finset.sum_nonneg hnn
  · unfold IsGoodConfig at hg
    push Not at hg
    obtain ⟨a, b, ha, hb, hab, hrc⟩ := hg
    have hmem : (a, b) ∈ badPairs W := by
      simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hab, ?_⟩
      by_cases h1 : a.1 = b.1
      · exact Or.inl h1
      · exact Or.inr (hrc h1)
    have h1 := Finset.single_le_sum hnn hmem
    have h2 : ∑ c : Fin W × Fin W,
        (if ∀ x ∈ ({c, (a, b).1, (a, b).2} : Finset (Fin W × Fin W)), ω x = true then (1 : ℝ) else 0)
        = (numOcc ω : ℝ) := by
      rw [numOcc_eq]
      apply Finset.sum_congr rfl; intro c _
      simp [ha, hb]
    have h3 : (fieldLIS ω : ℝ) ≤ numOcc ω := by exact_mod_cast fieldLIS_le_numOcc ω
    unfold Ybad; linarith

lemma exp_Ybad_le {W : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fieldExp W p Ybad ≤ 2 * (W : ℝ) ^ 3 * (2 * p ^ 2 + (W : ℝ) ^ 2 * p ^ 3) := by
  unfold Ybad
  rw [exp_sum]
  simp_rw [exp_sum, exp_occ]
  calc ∑ q ∈ badPairs W, ∑ c : Fin W × Fin W, p ^ ({c, q.1, q.2} : Finset (Fin W × Fin W)).card
      ≤ ∑ q ∈ badPairs W, (2 * p ^ 2 + (W : ℝ) ^ 2 * p ^ 3) := by
        apply Finset.sum_le_sum; intro q hq
        simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact sum_triple_le p hp0 hp1 q.1 q.2 hq.1
    _ = (badPairs W).card * (2 * p ^ 2 + (W : ℝ) ^ 2 * p ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (W : ℝ) ^ 3 * (2 * p ^ 2 + (W : ℝ) ^ 2 * p ^ 3) := by
        apply mul_le_mul_of_nonneg_right (card_badPairs W); positivity

end FLUaux

open FLUaux in
theorem solution (W : ℕ) (p a C : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (havg : ∀ n : ℕ, avgLis n ≤ a * Real.sqrt n + C) :
    fieldExp W p (fun ω => (fieldLIS ω : ℝ)) ≤
      a * Real.sqrt (p * (W : ℝ) ^ 2) + C + 8 * p ^ 2 * (W : ℝ) ^ 3 + 4 * p ^ 3 * (W : ℝ) ^ 5 := by
  have hsplit : (fun ω : GridConfig W => (fieldLIS ω : ℝ)) = fun ω =>
      (if IsGoodConfig ω then (fieldLIS ω : ℝ) else 0) +
        (if IsGoodConfig ω then (0 : ℝ) else (fieldLIS ω : ℝ)) := by
    funext ω; split_ifs <;> ring
  rw [hsplit, exp_add, field_good_sum]
  have hgood : fieldExp W p (fun ω => if IsGoodConfig ω then avgLis (numOcc ω) else 0) ≤
      a * Real.sqrt (p * (W : ℝ) ^ 2) + C := by
    calc fieldExp W p (fun ω => if IsGoodConfig ω then avgLis (numOcc ω) else 0)
        ≤ fieldExp W p (fun ω => a * Real.sqrt (numOcc ω : ℝ) + C * 1) := by
          apply exp_mono p hp0 hp1; intro ω
          have h0 : 0 ≤ a * Real.sqrt (numOcc ω : ℝ) := mul_nonneg ha (Real.sqrt_nonneg _)
          split_ifs
          · have := havg (numOcc ω); linarith
          · linarith
      _ = a * fieldExp W p (fun ω => Real.sqrt (numOcc ω : ℝ)) + C := by
          rw [exp_add, exp_const_mul, exp_const_mul, exp_one, mul_one]
      _ ≤ a * Real.sqrt (p * (W : ℝ) ^ 2) + C := by
          have := exp_sqrt_le (W := W) p hp0 hp1 (fun ω => (numOcc ω : ℝ)) (fun ω => by positivity)
          rw [exp_numOcc] at this
          nlinarith
  have hbad : fieldExp W p (fun ω => if IsGoodConfig ω then (0 : ℝ) else (fieldLIS ω : ℝ)) ≤
      2 * (W : ℝ) ^ 3 * (2 * p ^ 2 + (W : ℝ) ^ 2 * p ^ 3) :=
    (exp_mono p hp0 hp1 _ _ bad_pointwise).trans (exp_Ybad_le p hp0 hp1)
  have hW : 0 ≤ (W : ℝ) := by positivity
  have e1 : 0 ≤ p ^ 2 * (W : ℝ) ^ 3 := by positivity
  have e2 : 0 ≤ p ^ 3 * (W : ℝ) ^ 5 := by positivity
  nlinarith
