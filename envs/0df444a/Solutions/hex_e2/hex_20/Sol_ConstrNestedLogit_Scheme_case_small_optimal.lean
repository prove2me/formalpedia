-- Prove2me | solution 1 for ConstrNestedLogit.Scheme.case_small_optimal
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:54:06.798128+00:00
-- url     : https://prove2.me/submissions/36c60e96-e211-452a-a692-3c195ac5eb0a

import Mathlib
import Definitions.hex_be.hex_4a.Def_NestedLogitVariants_LP_Model
import Definitions.hex_7c.hex_f9.Def_ConstrNestedLogit_Scheme_Model

open ConstrNestedLogit.Scheme

theorem solution {ι : Type*} {n : ℕ}
    (I : NestedLogitVariants.LP.Instance ι n) (w : ι → Fin n → ℝ) (c : ι → ℝ)
    (hw : ∀ i j, 0 < w i j) (i : ι) (q : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (Sstar : Finset (Fin n)) (hSfeas : ConstrNestedLogit.Space.spaceFeasible w c i Sstar)
    (hSopt : ∀ S, ConstrNestedLogit.Space.spaceFeasible w c i S → obj10 I i u S ≤ obj10 I i u Sstar)
    (hcard : Sstar.card ≤ q)
    (x : Fin n → ℝ) (hx : optimal17 I w c i u Sstar x) :
    ConstrNestedLogit.Space.spaceFeasible w c i (roundDown x) ∧
      ∀ S, ConstrNestedLogit.Space.spaceFeasible w c i S → obj10 I i u S ≤ obj10 I i u (roundDown x) := by
  obtain ⟨⟨hb, hcap, hfix, hexcl⟩, hmax⟩ := hx
  have hround (j : Fin n) : j ∈ roundDown x ↔ x j = 1 := by
    simp [roundDown]
  have hsub : Sstar ⊆ roundDown x := fun j hj => (hround j).mpr (hfix j hj)
  constructor
  · calc
      ∑ j ∈ roundDown x, w i j = ∑ j ∈ roundDown x, w i j * x j := by
        exact Finset.sum_congr rfl fun j hj => by rw [(hround j).mp hj, mul_one]
      _ ≤ ∑ j, w i j * x j :=
        Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (hw i j).le (hb j).1
      _ ≤ c i := hcap
  · intro S hS
    apply (hSopt S hS).trans
    unfold obj10
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro k hk hkout
    have hxk := (hround k).mp hk
    apply le_of_not_gt
    intro hneg
    -- Dropping a nonfixed product of negative utility would improve the LP.
    let y : Fin n → ℝ := fun j => if j = k then 0 else x j
    have hy : feasible17 I w c i u Sstar y := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = k
        · simp [y, hj]
        · simpa [y, hj] using hb j
      · apply le_trans _ hcap
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw i j).le
        unfold y
        split
        · exact (hb j).1
        · exact le_rfl
      · intro j hj
        have hjk : j ≠ k := fun heq => hkout (heq ▸ hj)
        simp [y, hjk, hfix j hj]
      · intro j hj hex
        simp [y, hexcl j hj hex]
    apply (not_lt_of_ge (hmax y hy))
    unfold obj17
    refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ k, ?_⟩
    · intro j _
      by_cases hj : j = k
      · subst j
        simpa [y, hxk] using hneg.le
      · simp [y, hj]
    · simpa [y, hxk] using hneg
