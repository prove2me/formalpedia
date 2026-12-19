-- Prove2me | solution 1 for BoundedRandDistortion.corollary_2_9_subset_condition
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:11:38.937967+00:00
-- url     : https://prove2.me/submissions/c9970942-1d5e-40e5-ba39-7deb0e30d878

import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost

open BoundedRandDistortion MeasureTheory

private theorem frac_compl {V : Type*} [Fintype V] [Nonempty V] (P : V → Prop) :
    1 - voterFrac V P = voterFrac V (fun v => ¬ P v) := by
  classical
  unfold voterFrac
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (by positivity), one_mul, add_comm]
  have h := @Finset.card_filter_add_card_filter_not V Finset.univ P
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
  rw [Finset.card_univ] at h
  exact_mod_cast h.symm


private theorem vf_mono {V : Type*} [Fintype V] {P Q : V → Prop} (h : ∀ v, P v → Q v) :
    voterFrac V P ≤ voterFrac V Q := by
  classical
  unfold voterFrac
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h v (Finset.mem_filter.mp hv).2⟩

private noncomputable def gate (x w : ℝ) := (Set.Ioo 0 x).indicator (fun _ => w)

private theorem gate_int (x w : ℝ) : Integrable (gate x w) :=
  (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (by simp [Real.volume_Ioo]))

private theorem gate_val (x w : ℝ) (hx : 0 ≤ x) :
    (∫ t, gate x w t) = x * w := by
  unfold gate
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le hx]
  simp

private theorem cut_bound {V C : Type*} [Fintype V] [Fintype C]
    (x a : C → ℝ) (y : V → ℝ) (l : ℝ) (hx : ∀ j, 0 ≤ x j) (hy : ∀ v, 0 ≤ y v)
    (h : ∀ t : ℝ, 0 < t → ∑ j ∈ Finset.univ.filter (fun j => t < x j), a j ≤
        l * voterFrac V (fun v => t < y v)) :
    (∑ j, x j * a j) ≤ l * ((∑ v, y v) / Fintype.card V) := by
  classical
  have hxint : Integrable (fun t => ∑ j, gate (x j) (a j) t) :=
    integrable_finsetSum _ (fun j _ => gate_int _ _)
  have hyint : Integrable (fun t => l * ((∑ v, gate (y v) 1 t) / Fintype.card V)) :=
    ((integrable_finsetSum Finset.univ (fun v _ => gate_int (y v) 1)).div_const _).const_mul _
  have hsum := integral_mono hxint hyint (by
    intro t
    change (∑ j, gate (x j) (a j) t) ≤ l * ((∑ v, gate (y v) 1 t) / Fintype.card V)
    by_cases ht : 0 < t
    · have hv : voterFrac V (fun v => t < y v) =
          (∑ v, gate (y v) 1 t) / Fintype.card V := by
        simp only [gate, Set.indicator, Set.mem_Ioo, ht, true_and, Finset.sum_boole, voterFrac]
      rw [← hv]
      simpa only [gate, Set.indicator, Set.mem_Ioo, ht, true_and, Finset.sum_filter] using h t ht
    · simp [gate, Set.indicator, ht])
  rw [integral_finsetSum _ (fun j _ => gate_int (x j) (a j)),
    integral_const_mul, integral_div, integral_finsetSum _ (fun v _ => gate_int (y v) 1)] at hsum
  simp_rw [fun j => gate_val (x j) (a j) (hx j), fun v => gate_val (y v) 1 (hy v), mul_one] at hsum
  exact hsum

private theorem pair_excess {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d)
    (hc : IsConsistent E d) (i j : C) :
    socialCost d j ≤ socialCost d i + d (Sum.inr j) (Sum.inr i) * sPair E i j := by
  classical
  by_cases hij : i = j
  · subst j
    simp [hd.2.1]
  have hpoint (v : V) : d (.inr j) (.inl v) ≤ d (.inr i) (.inl v) +
      d (.inr j) (.inr i) * (if E.prefers v i j then 1 else 0) := by
    by_cases h : E.prefers v i j
    · rw [if_pos h, mul_one, add_comm]
      exact hd.2.2.2 _ _ _
    · rw [if_neg h, mul_zero, add_zero]
      let _ := E.strictTotal v
      exact hc v j i ((trichotomous_of _ i j).resolve_left h |>.resolve_left hij)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpoint v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hs
  rw [socialCost, socialCost, sPair, if_neg hij, voterFrac, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hs (by positivity)

theorem solution {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (D : C → ℝ) (hD : IsLottery D) (lam : ℝ) (hlam : 0 ≤ lam)
    (h : ∀ istar : C, ∀ J : Finset C, istar ∉ J →
      ∑ j ∈ J, sPair E istar j * D j ≤ lam * (1 - sCandSet E istar J)) :
    LotteryDistortionAtMost E D (1 + 2 * lam) := by
  classical
  intro d hd hc i
  let x (j : C) := d (.inr j) (.inr i)
  let y (v : V) := 2 * d (.inr i) (.inl v)
  let a (j : C) := sPair E i j * D j
  have cuts (t : ℝ) (ht : 0 < t) :
      ∑ j ∈ Finset.univ.filter (fun j => t < x j), a j ≤
        lam * voterFrac V (fun v => t < y v) := by
    let J := Finset.univ.filter (fun j => t < x j)
    have hi : i ∉ J := by simp [J, x, hd.2.1, ht.not_gt]
    refine (h i J hi).trans (mul_le_mul_of_nonneg_left ?_ hlam)
    rw [sCandSet, frac_compl]
    apply vf_mono
    intro v hv
    by_contra! hyn
    apply hv
    intro j hj
    have hdist := (Finset.mem_filter.mp hj).2
    let _ := E.strictTotal v
    rcases trichotomous_of (E.prefers v) i j with hp | he | hp
    · exact hp
    · exact (hi (he.symm ▸ hj)).elim
    · have tri := hd.2.2.2 (.inr j) (.inl v) (.inr i)
      rw [hd.2.2.1 (.inl v) (.inr i)] at tri
      change t < d (.inr j) (.inr i) at hdist
      unfold y at hyn
      linarith [hc v j i hp]
  have hcuts := cut_bound x a y lam (fun j => hd.1 _ _)
    (fun v => mul_nonneg (by norm_num) (hd.1 _ _)) cuts
  unfold y at hcuts
  rw [← Finset.mul_sum, mul_div_assoc] at hcuts
  calc
    expectedCost d D ≤ ∑ j, (D j * socialCost d i + x j * a j) := by
      apply Finset.sum_le_sum
      intro j _
      unfold x a
      nlinarith [mul_le_mul_of_nonneg_left (pair_excess E d hd hc i j) (hD.1 j)]
    _ = socialCost d i + ∑ j, x j * a j := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hD.2, one_mul]
    _ ≤ socialCost d i + lam * (2 * socialCost d i) := add_le_add_right hcuts _
    _ = (1 + 2 * lam) * socialCost d i := by ring
