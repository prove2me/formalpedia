-- Prove2me | solution 1 for FoundationsML.MultiClass.pairwise_comparison_minimizer_order_preserving
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:44:46.745688+00:00
-- url     : https://prove2.me/submissions/f569a6c5-873f-436e-ad77-3036f9eab5c5

import Mathlib

open Finset

namespace ZT5Aux

variable {K : ℕ}

/-- derivative of the risk along coordinate `i` -/
lemma hasDeriv_dir (φ : ℝ → ℝ) (hφd : ∀ z, DifferentiableAt ℝ φ z) (q f : Fin K → ℝ)
    (i : Fin K) :
    HasDerivAt (fun ε : ℝ => ∑ c, q c * ∑ k,
        φ ((f c + if c = i then ε else 0) - (f k + if k = i then ε else 0)))
      (q i * ∑ k, deriv φ (f i - f k) - ∑ c, q c * deriv φ (f c - f i)) 0 := by
  have hterm : ∀ c k, HasDerivAt (fun ε : ℝ =>
      φ ((f c + if c = i then ε else 0) - (f k + if k = i then ε else 0)))
      (deriv φ (f c - f k) * ((if c = i then 1 else 0) - (if k = i then 1 else 0))) 0 := by
    intro c k
    have hin : HasDerivAt (fun ε : ℝ => (f c + if c = i then ε else 0) -
        (f k + if k = i then ε else 0))
        ((if c = i then 1 else 0) - (if k = i then 1 else 0)) 0 := by
      refine HasDerivAt.sub ?_ ?_
      · split_ifs
        · exact (hasDerivAt_id 0).const_add _
        · simpa using hasDerivAt_const (0:ℝ) (f c)
      · split_ifs
        · exact (hasDerivAt_id 0).const_add _
        · simpa using hasDerivAt_const (0:ℝ) (f k)
    have := (hφd _).hasDerivAt.comp (0:ℝ) hin
    simp only [add_zero, ite_self] at this ⊢
    exact this
  have hall := HasDerivAt.fun_sum (u := univ) fun c _ =>
    (HasDerivAt.fun_sum (u := univ) fun k _ => hterm c k).const_mul (q c)
  refine hall.congr_deriv ?_
  -- compute the derivative value
  have e1 : ∀ c, q c * ∑ k, deriv φ (f c - f k) * ((if c = i then 1 else 0) - (if k = i then 1 else 0)) =
      (if c = i then q i * ∑ k, deriv φ (f i - f k) else 0) - q c * deriv φ (f c - f i) := by
    intro c
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ,
      if_true]
    split_ifs with h
    · subst h; ring
    · simp
  rw [sum_congr rfl fun c _ => e1 c, sum_sub_distrib, sum_ite_eq']
  simp

end ZT5Aux

open ZT5Aux in
theorem solution {K : ℕ} (φ : ℝ → ℝ) (hφm : Antitone φ) (hφs : ∀ z, 0 < z → φ z < φ (-z))
    (q : Fin K → ℝ) (f : Fin K → ℝ)
    (hmin : ∀ g : Fin K → ℝ, ∑ c, q c * ∑ k, φ (f c - f k) ≤ ∑ c, q c * ∑ k, φ (g c - g k))
    (i j : Fin K) (hij : q i < q j) :
    f i ≤ f j ∧
    ((∀ z, DifferentiableAt ℝ φ z) → deriv φ 0 < 0 → f i < f j) := by
  have hne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
  -- swapping argument
  have part1 : f i ≤ f j := by
    by_contra hcon
    push Not at hcon
    set σ := Equiv.swap i j
    set g : Fin K → ℝ := fun c => f (σ c)
    have hg := hmin g
    have hre : ∑ c, q c * ∑ k, φ (g c - g k) = ∑ c, q (σ c) * ∑ k, φ (f c - f k) := by
      simp only [g]
      rw [← Equiv.sum_comp σ (fun c => q (σ c) * ∑ k, φ (f c - f k))]
      refine sum_congr rfl fun c _ => ?_
      simp only [σ, Equiv.swap_apply_self]
      congr 1
      exact (Equiv.sum_comp (Equiv.swap i j) (fun k => φ (f (Equiv.swap i j c) - f k)))
    rw [hre] at hg
    set A : Fin K → ℝ := fun c => ∑ k, φ (f c - f k)
    have hdiff : ∑ c, q (σ c) * A c - ∑ c, q c * A c = (q j - q i) * (A i - A j) := by
      rw [← sum_sub_distrib]
      have : ∀ c, q (σ c) * A c - q c * A c =
          (if c = i then (q j - q i) * A i else 0) + (if c = j then (q i - q j) * A j else 0) := by
        intro c
        by_cases hci : c = i
        · subst hci; simp [σ, Equiv.swap_apply_left, hne]; ring
        · by_cases hcj : c = j
          · subst hcj; simp [σ, Equiv.swap_apply_right, hci]; ring
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hci hcj, hci, hcj]
      rw [sum_congr rfl fun c _ => this c, sum_add_distrib, sum_ite_eq', sum_ite_eq']
      simp; ring
    have hAij : A i - A j < 0 := by
      simp only [A]
      rw [← sum_sub_distrib]
      have hsplit : ∀ k, φ (f i - f k) - φ (f j - f k) ≤
          (if k = i then φ 0 - φ (f j - f i) else 0) + (if k = j then φ (f i - f j) - φ 0 else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [hne]
        · by_cases hkj : k = j
          · subst hkj; simp [Ne.symm hne]
          · simp only [hki, hkj, if_false, add_zero]
            have := hφm (show f j - f k ≤ f i - f k by linarith)
            linarith
      calc ∑ k, (φ (f i - f k) - φ (f j - f k))
          ≤ ∑ k, ((if k = i then φ 0 - φ (f j - f i) else 0) +
              (if k = j then φ (f i - f j) - φ 0 else 0)) := sum_le_sum fun k _ => hsplit k
        _ = φ (f i - f j) - φ (f j - f i) := by
            rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp
        _ < 0 := by
            have := hφs (f i - f j) (by linarith)
            rw [neg_sub] at this; linarith
    have : ∑ c, q (σ c) * A c - ∑ c, q c * A c < 0 := by
      rw [hdiff]; exact mul_neg_of_pos_of_neg (by linarith) hAij
    simp only [A] at this
    linarith
  refine ⟨part1, fun hφd hφ0 => ?_⟩
  rcases part1.lt_or_eq with h | h
  · exact h
  exfalso
  -- first-order conditions along coordinates i and j
  have hD : ∀ l, q l * ∑ k, deriv φ (f l - f k) - ∑ c, q c * deriv φ (f c - f l) = 0 := by
    intro l
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (hasDeriv_dir φ hφd q f l)
    refine Filter.Eventually.of_forall fun ε => ?_
    have := hmin (fun c => f c + if c = l then ε else 0)
    simpa using this
  have hi := hD i; have hj := hD j
  have hS : ∑ k, deriv φ (f i - f k) = ∑ k, deriv φ (f j - f k) := by rw [h]
  have hR : ∑ c, q c * deriv φ (f c - f i) = ∑ c, q c * deriv φ (f c - f j) := by rw [h]
  rw [hR] at hi; rw [← hS] at hj
  have hS0 : ∑ k, deriv φ (f i - f k) = 0 := by
    have : (q i - q j) * ∑ k, deriv φ (f i - f k) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (by linarith)
    · exact h0
  have hneg : ∑ k, deriv φ (f i - f k) < 0 := by
    have hle : ∀ k, deriv φ (f i - f k) ≤
        (if k = i then deriv φ 0 else 0) + (if k = j then deriv φ 0 else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [hne]
      · by_cases hkj : k = j
        · subst hkj; simp [Ne.symm hne, h]
        · simp only [hki, hkj, if_false, add_zero]; exact hφm.deriv_nonpos
    calc ∑ k, deriv φ (f i - f k)
        ≤ ∑ k, ((if k = i then deriv φ 0 else 0) + (if k = j then deriv φ 0 else 0)) :=
          sum_le_sum fun k _ => hle k
      _ = 2 * deriv φ 0 := by rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp; ring
      _ < 0 := by linarith
  linarith
