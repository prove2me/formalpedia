-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.policyValue_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:29:26.080183+00:00
-- url     : https://prove2.me/submissions/aaa6a7f1-01d1-4969-a3a8-d2263f22394e

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPPBnd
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

lemma row_upper {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (w : Fin n → ℝ) (K : ℝ) (hw : ∀ j, w j ≤ K) :
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) ≤ K := by
  apply csSup_le (hne.image _)
  rintro _ ⟨p, hp, rfl⟩
  have hpS := hS hp
  calc ∑ j, p j * w j ≤ ∑ j, p j * K :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (hpS.1 j)
    _ = K := by rw [← Finset.sum_mul, hpS.2, one_mul]

lemma row_lower {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (w : Fin n → ℝ) (K : ℝ) (hw : ∀ j, K ≤ w j) :
    K ≤ sSup ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) := by
  obtain ⟨p, hp⟩ := hne
  have hpS := hS hp
  have hb : BddAbove ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) := by
    refine ⟨∑ j, |w j|, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact bdd_simplex S hS w q hq
  refine le_trans ?_ (le_csSup hb ⟨p, hp, rfl⟩)
  calc K = ∑ j, p j * K := by rw [← Finset.sum_mul, hpS.2, one_mul]
    _ ≤ ∑ j, p j * w j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (hpS.1 j)

lemma pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

end RDPPBnd

open RobustOpt2009.RobustMDP RDPPBnd in
theorem solution {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N)
    (α β αN βN : ℝ) (hc : ∀ t i a, α ≤ M.cost t i a ∧ M.cost t i a ≤ β)
    (hT : ∀ i, αN ≤ M.terminal i ∧ M.terminal i ≤ βN) :
    ∀ (t : ℕ) (i : Fin n),
      αN + ((N - t : ℕ) : ℝ) * α ≤ Robust.policyValue M u t i ∧
      Robust.policyValue M u t i ≤ βN + ((N - t : ℕ) : ℝ) * β := by
  have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
      αN + ((N - t : ℕ) : ℝ) * α ≤ Robust.policyValue M u t i ∧
      Robust.policyValue M u t i ≤ βN + ((N - t : ℕ) : ℝ) * β := by
    intro k
    induction k with
    | zero =>
      intro t ht i
      rw [pv_ge M u t (by omega), show N - t = 0 by omega]
      simpa using hT i
    | succ k ih =>
      intro t ht i
      by_cases h : t < N
      · rw [pv_lt M u t h]
        have hN : ((N - t : ℕ) : ℝ) = ((N - (t + 1) : ℕ) : ℝ) + 1 := by
          rw [show N - t = N - (t + 1) + 1 by omega]; push_cast; ring
        have ih' := ih (t + 1) (by omega)
        rw [hN]
        unfold Robust.actionValue
        have h1 := row_lower _ (M.rows_nonempty ⟨t, h⟩ i (u ⟨t, h⟩ i)) (M.rows_simplex _ _ _)
          (Robust.policyValue M u (t + 1)) _ (fun j => (ih' j).1)
        have h1' := row_upper _ (M.rows_nonempty ⟨t, h⟩ i (u ⟨t, h⟩ i)) (M.rows_simplex _ _ _)
          (Robust.policyValue M u (t + 1)) _ (fun j => (ih' j).2)
        have h2 := hc ⟨t, h⟩ i (u ⟨t, h⟩ i)
        constructor <;> linarith [h2.1, h2.2]
      · rw [pv_ge M u t h, show N - t = 0 by omega]
        simpa using hT i
  exact fun t => key N t (by omega)
