-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.big_M_penalty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:07:54.484912+00:00
-- url     : https://prove2.me/submissions/d52ad47c-a024-4295-b1fb-f16a48422ce2

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

open RobustOpt2009.RobustMDP

lemma RDPBigM.sup_bounds {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty)
    (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) (L U : ℝ) (hv : ∀ j, L ≤ v j ∧ v j ≤ U) :
    L ≤ sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) ∧
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) ≤ U := by
  have hval : ∀ p ∈ S, L ≤ ∑ j, p j * v j ∧ ∑ j, p j * v j ≤ U := by
    intro p hp
    have hp' := hS hp
    constructor
    · calc L = ∑ j, p j * L := by rw [← Finset.sum_mul, hp'.2, one_mul]
        _ ≤ ∑ j, p j * v j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j).1 (hp'.1 j)
    · calc ∑ j, p j * v j ≤ ∑ j, p j * U :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j).2 (hp'.1 j)
        _ = U := by rw [← Finset.sum_mul, hp'.2, one_mul]
  have hb : BddAbove ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) :=
    ⟨U, by rintro _ ⟨p, hp, rfl⟩; exact (hval p hp).2⟩
  obtain ⟨p0, hp0⟩ := hne
  constructor
  · exact le_trans (hval p0 hp0).1 (le_csSup hb ⟨p0, hp0, rfl⟩)
  · exact csSup_le (Set.Nonempty.image _ ⟨p0, hp0⟩) (by rintro _ ⟨p, hp, rfl⟩; exact (hval p hp).2)

theorem solution {n m N : ℕ} (M : Robust.Model n m N) (t : Fin N) (i : Fin n)
    (a b : Fin m) (L U : ℝ) :
    (∀ v : Fin n → ℝ, (∀ j, L ≤ v j ∧ v j ≤ U) →
      M.cost t i b + (U - L) < M.cost t i a →
      Robust.actionValue M t i b v < Robust.actionValue M t i a v) ∧
    (∀ u : Robust.Control n m N, Robust.Greedy M u →
      (∀ j, L ≤ Robust.robustValue M (t.val + 1) j ∧ Robust.robustValue M (t.val + 1) j ≤ U) →
      M.cost t i b + (U - L) < M.cost t i a → u t i ≠ a) := by
  have key : ∀ v : Fin n → ℝ, (∀ j, L ≤ v j ∧ v j ≤ U) →
      M.cost t i b + (U - L) < M.cost t i a →
      Robust.actionValue M t i b v < Robust.actionValue M t i a v := by
    intro v hv hc
    unfold Robust.actionValue
    have h1 := RDPBigM.sup_bounds _ (M.rows_nonempty t i b) (M.rows_simplex t i b) v L U hv
    have h2 := RDPBigM.sup_bounds _ (M.rows_nonempty t i a) (M.rows_simplex t i a) v L U hv
    linarith [h1.2, h2.1]
  refine ⟨key, fun u hu hv hc hua => ?_⟩
  have hlt := key _ hv hc
  have hle := hu t i b
  rw [hua] at hle
  linarith
