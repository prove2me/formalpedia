-- Prove2me | solution 1 for CorreaThreshold.Nonadaptive.prop_A_1
-- status  : ACCEPTED   (disprove)
-- author  : @Helton
-- created : 2026-11-30T05:36:46.37062+00:00
-- url     : https://prove2.me/submissions/002372e6-d167-46dd-91ea-1ca82afcc927


import Definitions.hex_2e.hex_9e.Def_CorreaThreshold_Nonadaptive_Bernoulli

open CorreaThreshold.Nonadaptive

noncomputable section

private def b : ℝ := Real.exp 1 - 2

private def denom (u : ℝ) : ℝ := 2 + b * u

private def g (u v : ℝ) : ℝ :=
  1 - (u / denom u + v / denom v - (4 / 3) * (u / denom u) * (v / denom v))

private theorem b_bounds : 2 / 3 < b ∧ b < 3 / 4 := by
  dsimp [b]
  constructor
  · linarith [Real.exp_one_gt_d9]
  · linarith [Real.exp_one_lt_d9]

private theorem denom_pos {u : ℝ} (hu : 0 ≤ u) : 0 < denom u := by
  have hb : 0 < b := by linarith [b_bounds.1]
  dsimp [denom]
  positivity

private theorem fM_two (x : Fin 2 → ℝ) (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) :
    fM Finset.univ x = g (x 0) (x 1) := by
  have hU : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hP : ({0, 1} : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  rw [fM, hU, hP]
  rw [Finset.sum_insert (by decide : (∅ : Finset (Fin 2)) ∉
        ({ {0}, {1}, {0, 1} } : Finset (Finset (Fin 2)))),
      Finset.sum_insert (by decide : ({0} : Finset (Fin 2)) ∉
        ({ {1}, {0, 1} } : Finset (Finset (Fin 2)))),
      Finset.sum_insert (by decide : ({1} : Finset (Fin 2)) ∉
        ({ {0, 1} } : Finset (Finset (Fin 2))))]
  have hd0 : ({0, 1} : Finset (Fin 2)) \ {0} = {1} := by decide
  have hd1 : ({0, 1} : Finset (Fin 2)) \ {1} = {0} := by decide
  norm_num [hd0, hd1, Finset.prod_insert, g, denom, b]
  field_simp [show (2 + (Real.exp 1 - 2) * x 0) ≠ 0 from (denom_pos h0).ne',
    show (2 + (Real.exp 1 - 2) * x 1) ≠ 0 from (denom_pos h1).ne']
  <;> ring

private theorem g_decreases_first {u u' v : ℝ} (hu : 0 ≤ u) (huu' : u ≤ u')
    (hv : 0 ≤ v) (hv' : v ≤ 1) : g u' v ≤ g u v := by
  have hratio : u / denom u ≤ u' / denom u' := by
    apply (div_le_div_iff₀ (denom_pos hu) (denom_pos (hu.trans huu'))).2
    dsimp [denom]
    nlinarith only [huu']
  have hvlim : v / denom v ≤ 1 / 2 := by
    apply (div_le_iff₀ (denom_pos hv)).2
    have hb : 0 ≤ b := by linarith [b_bounds.1]
    have hprod := mul_nonneg hb hv
    dsimp [denom]
    linarith
  have hc : 0 ≤ 1 - 4 / 3 * (v / denom v) := by linarith
  have h := mul_le_mul_of_nonneg_right hratio hc
  dsimp [g]
  linarith

private def budget : ℝ := (8 * b - 16 / 3) / (8 * b / 3 - 2 * b ^ 2)

private theorem budget_data : 0 < budget ∧ budget ≤ 1 ∧
    budget * (8 * b / 3 - 2 * b ^ 2) = 8 * b - 16 / 3 := by
  obtain ⟨hb, hb'⟩ := b_bounds
  have hb0 : 0 < b := by linarith
  have hden : 0 < 8 * b / 3 - 2 * b ^ 2 := by
    nlinarith only [mul_pos hb0 (show 0 < 8 / 3 - 2 * b by linarith)]
  unfold budget
  exact ⟨div_pos (by linarith) hden,
    (div_le_one hden).mpr (by nlinarith only [hb', mul_nonneg hb0.le (sub_nonneg.mpr hb'.le)]),
    div_mul_cancel₀ _ hden.ne'⟩

private theorem g_at_budget {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = budget) :
    g u v = 1 - (u + v) / denom (u + v) := by
  have hflat : (u + v) * (8 * b / 3 - 2 * b ^ 2) = 8 * b - 16 / 3 :=
    hs.symm ▸ budget_data.2.2
  unfold g
  apply congrArg (fun z : ℝ => 1 - z)
  set U := denom u
  set V := denom v
  set S := denom (u + v)
  have hU : U ≠ 0 := (denom_pos hu).ne'
  have hV : V ≠ 0 := (denom_pos hv).ne'
  have hS : S ≠ 0 := (denom_pos (add_nonneg hu hv)).ne'
  field_simp [hU, hV, hS]
  simp only [U, V, S, denom]
  nlinarith only [congrArg (fun t : ℝ => t * u * v) hflat]

theorem solution : ¬ (∀ {n : ℕ} [NeZero n]
    (M : Finset (Fin n)) (hM : M.Nonempty) (a : ℝ)
    (ha1 : a ≤ 1) (x : Fin n → ℝ)
    (hx : (∀ j ∈ M, 0 ≤ x j) ∧ ∑ j ∈ M, x j ≤ a)
    (hmin : ∀ y : Fin n → ℝ, (∀ j ∈ M, 0 ≤ y j) →
      ∑ j ∈ M, y j ≤ a → fM M x ≤ fM M y),
    (∀ i ∈ M, ∀ j ∈ M, x i ≠ 0 → x j ≠ 0 → x i = x j) ∧
      ∑ j ∈ M, x j = a) := by
  intro h
  let x : Fin 2 → ℝ := ![budget / 3, 2 * budget / 3]
  have hb := budget_data.1
  have h0 : 0 < x 0 := by dsimp [x]; positivity
  have h1 : 0 < x 1 := by dsimp [x]; positivity
  have hs : x 0 + x 1 = budget := by dsimp [x]; ring
  have hmin (y : Fin 2 → ℝ) (hy : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ y j)
      (hsum : ∑ j ∈ (Finset.univ : Finset (Fin 2)), y j ≤ budget) :
      fM Finset.univ x ≤ fM Finset.univ y := by
    rw [Finset.sum_fin_eq_sum_range] at hsum
    norm_num [Finset.sum_range_succ] at hsum
    have hu := hy 0 (Finset.mem_univ 0)
    have hv := hy 1 (Finset.mem_univ 1)
    have he : y 0 ≤ budget - y 1 := by linarith
    have hw := hu.trans he
    have hv' : y 1 ≤ 1 := by linarith [budget_data.2.1]
    have hsum' : budget - y 1 + y 1 = budget := by ring
    rw [fM_two x h0.le h1.le, fM_two y hu hv]
    calc
      g (x 0) (x 1) = g (budget - y 1) (y 1) := by
        rw [g_at_budget h0.le h1.le hs, g_at_budget hw hv hsum', hs, hsum']
      _ ≤ g (y 0) (y 1) := g_decreases_first hu he hv hv'
  have hfin : ∑ j ∈ (Finset.univ : Finset (Fin 2)), x j ≤ budget := by
    rw [Finset.sum_fin_eq_sum_range]
    norm_num [Finset.sum_range_succ]
    linarith
  have hx : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ x j := by
    intro j _
    fin_cases j
    · exact h0.le
    · exact h1.le
  have heq := (h Finset.univ (Finset.univ_nonempty) budget budget_data.2.1 x ⟨hx, hfin⟩ hmin).1
    0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1) h0.ne' h1.ne'
  dsimp [x] at heq
  linarith

