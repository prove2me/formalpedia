-- Prove2me | solution 1 for SAInterp.Res2.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:51:58.340864+00:00
-- url     : https://prove2.me/submissions/541db1b3-58fa-40b6-ae8e-879f0ac0d237

import Mathlib
import Definitions.hex_f7.hex_2e.Def_SAInterp_Res2_Interp

open Polynomial SAInterp.Res2

lemma sa31_basis_eq {m : ℕ} (t : Fin m → ℝ) (i : Fin m) :
    lagrangeBasis t i = Lagrange.basis Finset.univ t i := by
  unfold lagrangeBasis Lagrange.basis Lagrange.basisDivisor
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_comm, one_div]

lemma sa31_interp {m : ℕ} (t : Fin m → ℝ) (ht : Function.Injective t) (p : ℝ[X])
    (hp : p.degree < m) (z : ℝ) :
    p.eval z = ∑ i, p.eval (t i) * (lagrangeBasis t i).eval z := by
  have h := Lagrange.eq_interpolate (s := Finset.univ) (v := t) (ht.injOn) (f := p)
    (by simpa using hp)
  conv_lhs => rw [h]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, sa31_basis_eq]

lemma sa31_omega_eval (d : ℕ) (k : Fin (d + 1)) :
    omega (d + 1) (k.val + 1) =
      (lagrangeBasis (fun i : Fin (d + 1) => (i.val : ℝ) + 1) k).eval 0 := by
  unfold omega lagrangeBasis
  rw [eval_prod]
  symm
  refine Finset.prod_bij' (fun i _ => i.val + 1)
    (fun j hj => ⟨j - 1, by simp at hj; omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp [Fin.ext_iff] at hi ⊢; omega
  · intro j hj; simp [Fin.ext_iff] at hj ⊢; omega
  · intro i hi; simp
  · intro j hj; simp at hj; simp; omega
  · intro i hi
    have hik : (i.val : ℝ) ≠ k.val := by
      simp [Fin.ext_iff] at hi; exact_mod_cast hi
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    push_cast
    have : (k.val : ℝ) + 1 - (i.val + 1) ≠ 0 := by
      intro h; apply hik; linarith
    field_simp
    ring

lemma sa31_diag (m : ℕ) : omega (m + 1) (m + 1) = (-1 : ℝ) ^ m := by
  have e : (Finset.Icc 1 (m + 1)).erase (m + 1) = Finset.Icc 1 m := by
    ext j; simp
  have hden : ∏ j ∈ Finset.Icc 1 m, (((m + 1 : ℕ) : ℝ) - (j : ℝ)) =
      ∏ j ∈ Finset.Icc 1 m, (j : ℝ) := by
    refine Finset.prod_nbij' (fun j => m + 1 - j) (fun j => m + 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp at hj ⊢; omega
    · intro j hj; simp at hj ⊢; omega
    · intro j hj; simp at hj ⊢; omega
    · intro j hj; simp at hj ⊢; omega
    · intro j hj
      simp at hj
      rw [Nat.cast_sub (by omega)]
  have hpos : ∏ j ∈ Finset.Icc 1 m, (j : ℝ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro j hj; simp at hj; exact_mod_cast (by omega : j ≠ 0)
  unfold omega
  rw [e, Finset.prod_div_distrib, Finset.prod_neg, hden, Nat.card_Icc, Nat.add_sub_cancel,
    mul_div_assoc, div_self hpos, mul_one]

lemma sa31_closed (m : ℕ) : ∀ k, 1 ≤ k → k ≤ m →
    omega m k = (-1 : ℝ) ^ (k - 1) * (m.choose k : ℝ) := by
  induction m with
  | zero => intro k h1 h2; omega
  | succ m ih =>
    intro k h1 h2
    rcases Nat.lt_or_ge k (m + 1) with hk | hk
    · have hk' : k ≤ m := by omega
      have e : (Finset.Icc 1 (m + 1)).erase k = insert (m + 1) ((Finset.Icc 1 m).erase k) := by
        ext j; simp; omega
      have hnot : m + 1 ∉ (Finset.Icc 1 m).erase k := by simp
      have hc := Nat.choose_mul_succ_eq m k
      have hc' : ((m.choose k : ℕ) : ℝ) * ((m : ℝ) + 1) =
          ((m + 1).choose k : ℝ) * ((m : ℝ) + 1 - k) := by
        have := congrArg (fun n : ℕ => (n : ℝ)) hc
        push_cast [Nat.cast_sub (by omega : k ≤ m + 1)] at this
        linarith
      have hne : ((m : ℝ) + 1 - k) ≠ 0 := by
        have : (k : ℝ) ≤ m := by exact_mod_cast hk'
        linarith
      unfold omega
      rw [e, Finset.prod_insert hnot]
      change _ * omega m k = _
      rw [ih k h1 hk']
      rw [show (k : ℝ) - ((m + 1 : ℕ) : ℝ) = -((m : ℝ) + 1 - k) by push_cast; ring]
      rw [div_neg, neg_div, neg_neg]
      rw [div_mul_eq_mul_div, div_eq_iff hne]
      push_cast
      linear_combination (-1 : ℝ) ^ (k - 1) * hc'
    · have : k = m + 1 := by omega
      subst this
      rw [sa31_diag]; simp

theorem solution (d : ℕ) :
    (∀ t : Fin (d + 1) → ℝ, Function.Injective t → ∀ p : ℝ[X], p.natDegree ≤ d →
      ∀ z : ℝ, p.eval z = ∑ i, p.eval (t i) * (SAInterp.Res2.lagrangeBasis t i).eval z) ∧
    (∀ k : Fin (d + 1),
      SAInterp.Res2.omega (d + 1) (k.val + 1) =
          (SAInterp.Res2.lagrangeBasis (fun i : Fin (d + 1) => (i.val : ℝ) + 1) k).eval 0 ∧
        SAInterp.Res2.omega (d + 1) (k.val + 1) =
          (-1 : ℝ) ^ k.val * ((d + 1).choose (k.val + 1) : ℝ)) ∧
    (∀ p : ℝ[X], p.natDegree ≤ d →
      p.eval 0 = ∑ k ∈ Finset.Icc 1 (d + 1), SAInterp.Res2.omega (d + 1) k * p.eval (k : ℝ)) := by
  have hdeg : ∀ p : ℝ[X], p.natDegree ≤ d → p.degree < ((d + 1 : ℕ) : WithBot ℕ) := fun p hp =>
    lt_of_le_of_lt (degree_le_of_natDegree_le hp) (by exact_mod_cast Nat.lt_succ_self d)
  refine ⟨fun t ht p hp z => sa31_interp t ht p (hdeg p hp) z, fun k => ⟨sa31_omega_eval d k, ?_⟩, ?_⟩
  · rw [sa31_closed (d + 1) (k.val + 1) (by omega) (by omega)]; simp
  · intro p hp
    have hinj : Function.Injective (fun i : Fin (d + 1) => (i.val : ℝ) + 1) := by
      intro a b h; simpa [Fin.ext_iff] using h
    rw [sa31_interp _ hinj p (hdeg p hp) 0]
    refine Finset.sum_bij' (fun i _ => i.val + 1)
      (fun j hj => ⟨j - 1, by simp at hj; omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro i _; simp; omega
    · intro j _; simp
    · intro i _; simp
    · intro j hj; simp at hj; simp; omega
    · intro i _
      rw [sa31_omega_eval d i, mul_comm]
      push_cast; rfl
