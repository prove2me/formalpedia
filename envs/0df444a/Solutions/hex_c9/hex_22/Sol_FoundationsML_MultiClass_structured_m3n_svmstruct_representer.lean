-- Prove2me | solution 1 for FoundationsML.MultiClass.structured_m3n_svmstruct_representer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:03:01.912796+00:00
-- url     : https://prove2.me/submissions/81040379-d37e-4571-84f1-ad79f9d163da

import Mathlib

theorem solution {X Y F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m : ℕ}
    (Φ : X → Y → F) (L : Y → Y → ℝ) (C : ℝ) (x : Fin m → X) (y : Fin m → Y) (w : F) :
    ∃ α : Fin m → Y → ℝ,
      (∀ j z, inner ℝ (∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y'))
          (Φ (x j) (y j) - Φ (x j) z) =
        ∑ i, ∑ y', α i y' * inner ℝ (Φ (x i) (y i) - Φ (x i) y') (Φ (x j) (y j) - Φ (x j) z)) ∧
      (∀ j z, inner ℝ (∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y'))
          (Φ (x j) (y j) - Φ (x j) z) = inner ℝ w (Φ (x j) (y j) - Φ (x j) z)) ∧
      ‖∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y')‖ ≤ ‖w‖ ∧
      (1 / 2) * ‖∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y')‖ ^ 2 +
          C * ∑ i, (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
            (fun y' => max 0 (L (y i) y' - inner ℝ
              (∑ i', ∑ y'', α i' y'' • (Φ (x i') (y i') - Φ (x i') y''))
              (Φ (x i) (y i) - Φ (x i) y'))) ≤
        (1 / 2) * ‖w‖ ^ 2 + C * ∑ i, (Finset.univ.erase (y i)).sup'
          Finset.univ_nontrivial.erase_nonempty
            (fun y' => max 0 (L (y i) y' - inner ℝ w (Φ (x i) (y i) - Φ (x i) y'))) ∧
      (1 / 2) * ‖∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y')‖ ^ 2 +
          C * ∑ i, (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
            (fun y' => L (y i) y' * max 0 (1 - inner ℝ
              (∑ i', ∑ y'', α i' y'' • (Φ (x i') (y i') - Φ (x i') y''))
              (Φ (x i) (y i) - Φ (x i) y'))) ≤
        (1 / 2) * ‖w‖ ^ 2 + C * ∑ i, (Finset.univ.erase (y i)).sup'
          Finset.univ_nontrivial.erase_nonempty
            (fun y' => L (y i) y' * max 0 (1 - inner ℝ w (Φ (x i) (y i) - Φ (x i) y'))) := by
  set d : Fin m × Y → F := fun p => Φ (x p.1) (y p.1) - Φ (x p.1) p.2 with hd
  set K : Submodule ℝ F := Submodule.span ℝ (Set.range d) with hK
  haveI : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range d)
  set w' := K.starProjection w with hw'
  have hmem : w' ∈ K := K.starProjection_apply_mem w
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  refine ⟨fun i y' => c (i, y'), ?_⟩
  have hw'eq : ∑ i, ∑ y', c (i, y') • (Φ (x i) (y i) - Φ (x i) y') = w' := by
    rw [← hc, Fintype.sum_prod_type]
  have hinner : ∀ j z, inner ℝ w' (Φ (x j) (y j) - Φ (x j) z) =
      inner ℝ w (Φ (x j) (y j) - Φ (x j) z) := by
    intro j z
    have hz : Φ (x j) (y j) - Φ (x j) z ∈ K := Submodule.subset_span ⟨(j, z), rfl⟩
    have := K.starProjection_inner_eq_zero w _ hz
    rw [inner_sub_left] at this
    linarith
  have hnorm : ‖w'‖ ≤ ‖w‖ := K.norm_starProjection_apply_le w
  simp only [hw'eq]
  refine ⟨fun j z => ?_, hinner, hnorm, ?_, ?_⟩
  · rw [← hw'eq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inner]
    exact Finset.sum_congr rfl fun y' _ => inner_smul_left _ _ _
  · simp only [hinner]
    have : ‖w'‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith
  · simp only [hinner]
    have : ‖w'‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith
