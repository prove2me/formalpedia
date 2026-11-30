-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.value_cost_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:55:33.22107+00:00
-- url     : https://prove2.me/submissions/13820ae6-359b-4273-856f-f05ab3192f2d

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPCS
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

lemma row_step {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (w w' : Fin n → ℝ) (K : ℝ) (hw : ∀ j, w j ≤ w' j + K) :
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * w j) '' S) ≤
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * w' j) '' S) + K := by
  have hb : BddAbove ((fun p : Fin n → ℝ => ∑ j, p j * w' j) '' S) := by
    refine ⟨∑ j, |w' j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_simplex S hS w' p hp
  apply csSup_le (hne.image _)
  rintro _ ⟨p, hp, rfl⟩
  have hpS := hS hp
  have h1 : ∑ j, p j * w j ≤ ∑ j, p j * w' j + K := by
    calc ∑ j, p j * w j ≤ ∑ j, p j * (w' j + K) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (hpS.1 j)
      _ = ∑ j, p j * w' j + K * ∑ j, p j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, p j * w' j + K := by rw [hpS.2, mul_one]
  exact le_trans h1 (add_le_add (le_csSup hb ⟨p, hp, rfl⟩) (le_refl K))

lemma rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]

lemma pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

lemma av_shift {n m N : ℕ} (M M' : Robust.Model n m N) (hrows : M'.rows = M.rows) (κ C : ℝ)
    (hc : ∀ t i a, M'.cost t i a = M.cost t i a + κ)
    (t : Fin N) (i : Fin n) (a : Fin m) (v v' : Fin n → ℝ) (hv : ∀ j, v' j = v j + C) :
    Robust.actionValue M' t i a v' = Robust.actionValue M t i a v + (C + κ) := by
  unfold Robust.actionValue
  rw [hrows, hc]
  have h1 := row_step (M.rows t i a) (M.rows_nonempty _ _ _) (M.rows_simplex _ _ _) v' v C
    (fun j => by rw [hv j])
  have h2 := row_step (M.rows t i a) (M.rows_nonempty _ _ _) (M.rows_simplex _ _ _) v v' (-C)
    (fun j => by rw [hv j]; linarith)
  linarith

end RDPCS

open RobustOpt2009.RobustMDP RDPCS in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M M' : Robust.Model n m N)
    (hrows : M'.rows = M.rows) (κ κ0 : ℝ)
    (hc : ∀ t i a, M'.cost t i a = M.cost t i a + κ)
    (hT : ∀ i, M'.terminal i = M.terminal i + κ0) :
    (∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M' t i = Robust.robustValue M t i + (κ0 + ((N - t : ℕ) : ℝ) * κ)) ∧
    (∀ (u : Robust.Control n m N) (t : ℕ) (i : Fin n),
      Robust.policyValue M' u t i = Robust.policyValue M u t i + (κ0 + ((N - t : ℕ) : ℝ) * κ)) := by
  have hN : ∀ t, t < N → ((N - t : ℕ) : ℝ) = ((N - (t + 1) : ℕ) : ℝ) + 1 := by
    intro t h; rw [show N - t = N - (t + 1) + 1 by omega]; push_cast; ring
  constructor
  · have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
        Robust.robustValue M' t i = Robust.robustValue M t i + (κ0 + ((N - t : ℕ) : ℝ) * κ) := by
      intro k
      induction k with
      | zero =>
        intro t ht i
        rw [rv_ge M' t (by omega), rv_ge M t (by omega), show N - t = 0 by omega, hT]; simp
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · rw [rv_lt M' t h, rv_lt M t h]
          show (⨅ a : Fin m, Robust.actionValue M' ⟨t, h⟩ i a (Robust.robustValue M' (t + 1))) =
            (⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1))) +
              (κ0 + ((N - t : ℕ) : ℝ) * κ)
          have hA : ∀ a, Robust.actionValue M' ⟨t, h⟩ i a (Robust.robustValue M' (t + 1)) =
              Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) +
                (κ0 + ((N - t : ℕ) : ℝ) * κ) := by
            intro a
            rw [av_shift M M' hrows κ _ hc ⟨t, h⟩ i a _ _ (ih (t + 1) (by omega)), hN t h]
            ring
          simp only [hA]
          exact (ciInf_add (Set.finite_range _).bddBelow _).symm
        · rw [rv_ge M' t h, rv_ge M t h, show N - t = 0 by omega, hT]; simp
    exact fun t => key N t (by omega)
  · intro u
    have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
        Robust.policyValue M' u t i = Robust.policyValue M u t i + (κ0 + ((N - t : ℕ) : ℝ) * κ) := by
      intro k
      induction k with
      | zero =>
        intro t ht i
        rw [pv_ge M' u t (by omega), pv_ge M u t (by omega), show N - t = 0 by omega, hT]; simp
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · rw [pv_lt M' u t h, pv_lt M u t h]
          show Robust.actionValue M' ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M' u (t + 1)) =
            Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) +
              (κ0 + ((N - t : ℕ) : ℝ) * κ)
          rw [av_shift M M' hrows κ _ hc ⟨t, h⟩ i _ _ _ (ih (t + 1) (by omega)), hN t h]
          ring
        · rw [pv_ge M' u t h, pv_ge M u t h, show N - t = 0 by omega, hT]; simp
    exact fun t => key N t (by omega)
