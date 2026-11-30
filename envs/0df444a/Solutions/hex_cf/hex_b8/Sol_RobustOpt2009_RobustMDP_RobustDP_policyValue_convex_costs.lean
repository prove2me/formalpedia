-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.policyValue_convex_costs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:11:15.699944+00:00
-- url     : https://prove2.me/submissions/4603586a-98ed-4116-ac33-8d8b8bb7feab

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPConv
open RobustOpt2009.RobustMDP

lemma bdd_simplex {n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    ∀ x ∈ S, ∑ j, x j * v j ≤ ∑ j, |v j| := by
  intro x hx
  have hx' : x ∈ stdSimplex ℝ (Fin n) := hS hx
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := hx'.1 j
  have h1 : x j ≤ 1 := by
    rw [← hx'.2]; exact Finset.single_le_sum (fun i _ => hx'.1 i) (Finset.mem_univ j)
  calc x j * v j ≤ x j * |v j| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ 1 * |v j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |v j| := one_mul _

lemma row_conv {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (w w0 w1 : Fin n → ℝ) (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hw : ∀ j, w j ≤ l * w0 j + (1 - l) * w1 j) :
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) ≤
      l * sSup ((fun p : Fin n → ℝ => ∑ j, p j * w0 j) '' S) +
        (1 - l) * sSup ((fun p : Fin n → ℝ => ∑ j, p j * w1 j) '' S) := by
  have hb : ∀ v : Fin n → ℝ, BddAbove ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) := by
    intro v
    refine ⟨∑ j, |v j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_simplex S hS v p hp
  apply csSup_le (hne.image _)
  rintro _ ⟨p, hp, rfl⟩
  have hpS := hS hp
  have e1 : ∑ j, p j * w j ≤ l * ∑ j, p j * w0 j + (1 - l) * ∑ j, p j * w1 j := by
    calc ∑ j, p j * w j ≤ ∑ j, p j * (l * w0 j + (1 - l) * w1 j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (hpS.1 j)
      _ = l * ∑ j, p j * w0 j + (1 - l) * ∑ j, p j * w1 j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
  have e2 := le_csSup (hb w0) ⟨p, hp, rfl⟩
  have e3 := le_csSup (hb w1) ⟨p, hp, rfl⟩
  have := mul_le_mul_of_nonneg_left e2 hl0
  have := mul_le_mul_of_nonneg_left e3 (by linarith : (0:ℝ) ≤ 1 - l)
  simp only at *
  linarith

lemma pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

end RDPConv

open RobustOpt2009.RobustMDP RDPConv in
theorem solution {n m N : ℕ} (M M0 M1 : Robust.Model n m N)
    (h0 : M0.rows = M.rows) (h1 : M1.rows = M.rows) (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hc : ∀ t i a, M.cost t i a = l * M0.cost t i a + (1 - l) * M1.cost t i a)
    (hT : ∀ i, M.terminal i = l * M0.terminal i + (1 - l) * M1.terminal i)
    (u : Robust.Control n m N) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.policyValue M u t i ≤
        l * Robust.policyValue M0 u t i + (1 - l) * Robust.policyValue M1 u t i := by
  have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
      Robust.policyValue M u t i ≤
        l * Robust.policyValue M0 u t i + (1 - l) * Robust.policyValue M1 u t i := by
    intro k
    induction k with
    | zero =>
      intro t ht i
      rw [pv_ge M u t (by omega), pv_ge M0 u t (by omega), pv_ge M1 u t (by omega), hT i]
    | succ k ih =>
      intro t ht i
      by_cases h : t < N
      · rw [pv_lt M u t h, pv_lt M0 u t h, pv_lt M1 u t h]
        unfold Robust.actionValue
        have hr := row_conv (M.rows ⟨t, h⟩ i (u ⟨t, h⟩ i)) (M.rows_nonempty _ _ _) (M.rows_simplex _ _ _)
          (Robust.policyValue M u (t + 1)) (Robust.policyValue M0 u (t + 1))
          (Robust.policyValue M1 u (t + 1)) l hl0 hl1 (ih (t + 1) (by omega))
        beta_reduce
        rw [h0, h1, hc]
        linarith
      · rw [pv_ge M u t h, pv_ge M0 u t h, pv_ge M1 u t h, hT i]
  exact fun t => key N t (by omega)
