-- Prove2me | solution 1 for ReadTwiceCount.corollary_4_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:59.004131+00:00
-- url     : https://prove2.me/submissions/bd2ca648-c4c8-4fd6-a305-f02ef2eb69d9

import Mathlib
import Definitions.hex_70.hex_d3.Def_ReadTwiceCount_DTree

open ReadTwiceCount

private lemma factor_bounds (l : Label) (y : ℝ) (hy : 1 ≤ y) :
    0 < l.factor y ∧ l.factor y < 1 ∧ 1 / (y + 1) ≤ 1 - l.factor y := by
  have h : 0 < y + 1 := by linarith
  have hs : y / (y + 1) + 1 / (y + 1) = 1 := by
    rw [← add_div, div_self h.ne']
  have hle := div_le_div_of_nonneg_right hy h.le
  cases l <;> simp only [Label.factor] <;>
    refine ⟨by positivity, (div_lt_one h).2 (by linarith), by linarith⟩

private lemma factor_deriv (l : Label) (y : ℝ) (hy : 1 ≤ y) :
    ∃ r, HasDerivAt l.factor r y ∧ |r| = 1 / (y + 1) ^ 2 := by
  have h : y + 1 ≠ 0 := by linarith
  have hd := (hasDerivAt_id' y).add_const 1
  cases l with
  | EQ =>
    refine ⟨-1 / (y + 1) ^ 2, ?_, ?_⟩
    · change HasDerivAt (fun z => 1 / (z + 1)) _ _
      simpa [Pi.div_def] using (hasDerivAt_const y (1 : ℝ)).div hd h
    · rw [abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg _)]
  | NEQ =>
    refine ⟨1 / (y + 1) ^ 2, ?_, abs_of_nonneg (by positivity)⟩
    change HasDerivAt (fun z => z / (z + 1)) _ _
    simpa [Pi.div_def] using (hasDerivAt_id' y).div hd h

private lemma merge_bound (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb' : b ≤ 1) :
    a * (1 - b ^ 2) + b * (1 - a ^ 2) ≤ 1 - a ^ 2 * b ^ 2 := by
  have hab : a * b ≤ 1 := (mul_le_of_le_one_right ha hb').trans ha'
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'))
    (sub_nonneg.mpr hab)
  linarith only [h]

private lemma product_bound {n : ℕ} (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1) (s : Finset (Fin n)) :
    ∑ i ∈ s, Real.sqrt (c * ∏ j ∈ s.erase i, f j) * (1 - f i) ≤
      1 - c * ∏ j ∈ s, f j := by
  induction s using Finset.induction_on with
  | empty => simpa using sub_nonneg.mpr hc'
  | @insert i s hi ih =>
    have hp : 0 ≤ c * ∏ j ∈ s, f j :=
      mul_nonneg hc (Finset.prod_nonneg fun j _ => hf j)
    have hp' : c * ∏ j ∈ s, f j ≤ 1 :=
      (mul_le_of_le_one_right hc
        (Finset.prod_le_one (fun j _ => hf j) (fun j _ => hf' j))).trans hc'
    rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.prod_insert hi]
    calc
      _ = Real.sqrt (c * ∏ j ∈ s, f j) * (1 - f i) +
          Real.sqrt (f i) * ∑ k ∈ s, Real.sqrt (c * ∏ j ∈ s.erase k, f j) * (1 - f k) := by
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hik : i ≠ k := fun he => hi (he ▸ hk)
        have he : i ∉ s.erase k := fun h => hi (Finset.mem_of_mem_erase h)
        rw [Finset.erase_insert_of_ne hik, Finset.prod_insert he, mul_left_comm c,
          Real.sqrt_mul (hf i), mul_assoc]
      _ ≤ Real.sqrt (c * ∏ j ∈ s, f j) * (1 - f i) +
          Real.sqrt (f i) * (1 - c * ∏ j ∈ s, f j) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _))
      _ ≤ _ := by
        have h := merge_bound _ _ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hp')
          (Real.sqrt_le_one.mpr (hf' i))
        rw [Real.sq_sqrt (hf i), Real.sq_sqrt hp] at h
        rw [mul_comm (f i), ← mul_assoc]
        exact h

private lemma descriptor_range (d : Descriptor) (hd : d.Nonsingular)
    (y : Fin d.n → ℝ) (hy : ∀ i, 1 ≤ y i) :
    0 ≤ d.Q y ∧ d.Q y < 1 := by
  let f := fun i => (d.label i).factor (y i)
  have hf (i) : 0 < f i := (factor_bounds _ _ (hy i)).1
  have hf' (i) : f i < 1 := (factor_bounds _ _ (hy i)).2.1
  have hp : 0 < ∏ i, f i := Finset.prod_pos (fun i _ => hf i)
  have hp' : ∏ i, f i ≤ 1 :=
    Finset.prod_le_one (fun i _ => (hf i).le) (fun i _ => (hf' i).le)
  change 0 ≤ (1 / 2 : ℝ) ^ d.t * ∏ i, f i ∧ (1 / 2 : ℝ) ^ d.t * ∏ i, f i < 1
  refine ⟨mul_nonneg (by positivity) hp.le, ?_⟩
  rcases hd with ht | hn
  · exact (mul_le_of_le_one_right (by positivity) hp').trans_lt
      (pow_lt_one₀ (by norm_num) (by norm_num) ht)
  · let i : Fin d.n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hlt : ∏ j, f j < 1 := by
      simpa using Finset.prod_lt_prod (s := Finset.univ) (g := fun _ => (1 : ℝ))
        (fun j _ => hf j) (fun j _ => (hf' j).le) ⟨i, Finset.mem_univ _, hf' i⟩
    exact (mul_le_of_le_one_left hp.le (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt hlt

private lemma partial_bound (d : Descriptor) (y : Fin d.n → ℝ) (hy : ∀ i, 1 ≤ y i)
    (hq : d.Q y < 1) (i : Fin d.n) :
    Real.sqrt |d.partialDeriv y i| ≤
      Real.sqrt ((1 / 2 : ℝ) ^ d.t *
        ∏ j ∈ Finset.univ.erase i, (d.label j).factor (y j)) *
        (1 - (d.label i).factor (y i)) / (1 - d.Q y) := by
  let b := (1 / 2 : ℝ) ^ d.t * ∏ j ∈ Finset.univ.erase i, (d.label j).factor (y j)
  have hb : 0 ≤ b := mul_nonneg (by positivity)
    (Finset.prod_nonneg fun j _ => (factor_bounds _ _ (hy j)).1.le)
  have heq : (fun z => d.Q (Function.update y i z)) =
      fun z => b * (d.label i).factor z := by
    funext z
    unfold Descriptor.Q b
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, ← mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  obtain ⟨r, hr, hr'⟩ := factor_deriv (d.label i) (y i) (hy i)
  have hQ : HasDerivAt (fun z => d.Q (Function.update y i z)) (b * r) (y i) := by
    rw [heq]
    exact hr.const_mul b
  have hden := sub_pos.mpr hq
  have hne : 1 - d.Q (Function.update y i (y i)) ≠ 0 := by
    rw [Function.update_eq_self]
    exact hden.ne'
  have hv : d.partialDeriv y i = b * r / (1 - d.Q y) ^ 2 := by
    unfold Descriptor.partialDeriv Descriptor.value
    simpa only [Pi.div_def, Function.update_eq_self, zero_mul, one_mul, sub_neg_eq_add, zero_add]
      using ((hasDerivAt_const (y i) (1 : ℝ)).div (hQ.const_sub 1) hne).deriv
  rw [hv, abs_div, abs_mul, abs_of_nonneg hb, abs_of_nonneg (sq_nonneg (1 - d.Q y)),
    Real.sqrt_div (mul_nonneg hb (abs_nonneg _)), Real.sqrt_mul hb, Real.sqrt_sq hden.le,
    hr', Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by linarith [hy i])]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (factor_bounds _ _ (hy i)).2.2 (Real.sqrt_nonneg b)) hden.le

private lemma node_bound (d : Descriptor) (hd : d.Nonsingular)
    (y : Fin d.n → ℝ) (hy : ∀ i, 1 ≤ y i) :
    1 ≤ d.value y ∧ ∑ i, Real.sqrt |d.partialDeriv y i| ≤ 1 := by
  obtain ⟨hq, hq'⟩ := descriptor_range d hd y hy
  have hden := sub_pos.mpr hq'
  refine ⟨(one_le_div hden).mpr (sub_le_self _ hq), ?_⟩
  refine (Finset.sum_le_sum (fun i _ => partial_bound d y hy hq' i)).trans ?_
  rw [← Finset.sum_div, div_le_one hden]
  exact product_bound _ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    (fun i => (d.label i).factor (y i)) (fun i => (factor_bounds _ _ (hy i)).1.le)
    (fun i => (factor_bounds _ _ (hy i)).2.1.le) Finset.univ

private lemma tree_bound (T : DTree) (hT : T.WellFormed) (x : List ℕ → ℝ)
    (hx : ∀ u ∈ T.leaves, 1 ≤ x u) :
    1 ≤ T.eval x ∧ ∑ u ∈ T.leaves, Real.sqrt (T.pathDeriv x u) ≤ 1 := by
  induction T generalizing x with
  | leaf => simpa [DTree.eval, DTree.leaves, DTree.pathDeriv] using hx [] (by simp [DTree.leaves])
  | const r => simpa [DTree.eval, DTree.leaves, DTree.WellFormed] using hT
  | node t n label child ih =>
    rw [DTree.WellFormed] at hT
    rw [DTree.leaves] at hx
    let X : Fin n → List ℕ → ℝ := fun j p => x (j.val :: p)
    let y := fun j => (child j).eval (X j)
    have hc (j : Fin n) : 1 ≤ y j ∧
        ∑ p ∈ (child j).leaves, Real.sqrt ((child j).pathDeriv (X j) p) ≤ 1 := by
      apply ih j (hT.2 j) (X j)
      intro p hp
      exact hx _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩)
    obtain ⟨hv, hd⟩ := node_bound (DTree.desc t n label) hT.1 y (fun j => (hc j).1)
    rw [DTree.eval, DTree.leaves]
    refine ⟨hv, ?_⟩
    have disj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun j => (child j).leaves.image (List.cons j.val)) := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro u hu hu'
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q, _, he⟩ := Finset.mem_image.mp hu'
      exact hij (Fin.ext (List.cons.inj he.symm).1)
    rw [Finset.sum_biUnion disj]
    refine le_trans (Finset.sum_le_sum ?_) hd
    intro j _
    rw [Finset.sum_image List.cons_injective.injOn]
    let b := |(DTree.desc t n label).partialDeriv y j|
    calc
      _ = Real.sqrt b * ∑ p ∈ (child j).leaves,
          Real.sqrt ((child j).pathDeriv (X j) p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [DTree.pathDeriv, dif_pos j.isLt, Real.sqrt_mul (abs_nonneg _)]
        rfl
      _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg b) (hc j).2

theorem solution (T : DTree) (hT : T.WellFormed) (x : List ℕ → ℝ)
    (hx : ∀ u ∈ T.leaves, 1 ≤ x u) :
    ∑ u ∈ T.leaves, Real.sqrt (T.pathDeriv x u) ≤ 1 := by
  exact (tree_bound T hT x hx).2
