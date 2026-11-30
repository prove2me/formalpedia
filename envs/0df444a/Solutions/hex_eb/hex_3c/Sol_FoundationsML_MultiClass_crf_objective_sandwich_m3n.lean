-- Prove2me | solution 1 for FoundationsML.MultiClass.crf_objective_sandwich_m3n
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:12.277519+00:00
-- url     : https://prove2.me/submissions/325f7313-a684-4518-adee-52f514875dff

import Theorems.hex_4a.hex_8f.Thm_FoundationsML_MultiClass_structured_m3n_svmstruct_surrogate_bound

open FoundationsML.MultiClass

theorem solution {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] {N : ℕ}
    (Φ : X → Y → EuclideanSpace ℝ (Fin N)) (L : Y → Y → ℝ)
    (hL0 : ∀ y y', 0 ≤ L y y') (hLd : ∀ y, L y y = 0)
    (w : EuclideanSpace ℝ (Fin N)) (x : X) (yi : Y) :
    (Finset.univ.erase yi).sup' Finset.univ_nontrivial.erase_nonempty (fun y =>
        max 0 (L yi y - inner ℝ w (Φ x yi - Φ x y))) ≤
      Real.log (∑ y, Real.exp (L yi y - inner ℝ w (Φ x yi - Φ x y))) ∧
    Real.log (∑ y, Real.exp (L yi y - inner ℝ w (Φ x yi - Φ x y))) ≤
      (Finset.univ.erase yi).sup' Finset.univ_nontrivial.erase_nonempty (fun y =>
        max 0 (L yi y - inner ℝ w (Φ x yi - Φ x y))) + Real.log (Fintype.card Y) ∧
    (∀ y' : Y, (∀ y, inner ℝ w (Φ x y) ≤ inner ℝ w (Φ x y')) →
      L yi y' ≤ Real.log (∑ y, Real.exp (L yi y - inner ℝ w (Φ x yi - Φ x y)))) := by
  set g : Y → ℝ := fun y => L yi y - inner ℝ w (Φ x yi - Φ x y) with hg
  have hgi : g yi = 0 := by simp [hg, hLd]
  have hpos : 0 < ∑ y, Real.exp (g y) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hle : ∀ y, g y ≤ Real.log (∑ y, Real.exp (g y)) := by
    intro y
    rw [Real.le_log_iff_exp_le hpos]
    exact Finset.single_le_sum (f := fun y => Real.exp (g y)) (fun j _ => (Real.exp_pos _).le)
      (Finset.mem_univ y)
  have h1 : (Finset.univ.erase yi).sup' Finset.univ_nontrivial.erase_nonempty (fun y =>
      max 0 (g y)) ≤ Real.log (∑ y, Real.exp (g y)) := by
    refine Finset.sup'_le _ _ fun y _ => max_le ?_ (hle y)
    rw [← hgi]; exact hle yi
  refine ⟨h1, ?_, ?_⟩
  · set M := (Finset.univ.erase yi).sup' Finset.univ_nontrivial.erase_nonempty (fun y =>
      max 0 (g y))
    have hM : ∀ y, g y ≤ M := by
      intro y
      by_cases hy : y = yi
      · subst hy
        rw [hgi]
        obtain ⟨z, hz⟩ := exists_ne y
        exact le_trans (le_max_left _ _) (Finset.le_sup' (fun y => max 0 (g y))
          (Finset.mem_erase.2 ⟨hz, Finset.mem_univ _⟩))
      · exact le_trans (le_max_right _ _) (Finset.le_sup' (fun y => max 0 (g y))
          (Finset.mem_erase.2 ⟨hy, Finset.mem_univ _⟩))
    have hc : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add, Real.exp_log hc]
    calc ∑ y, Real.exp (g y) ≤ ∑ _y : Y, Real.exp M :=
          Finset.sum_le_sum fun y _ => Real.exp_le_exp.2 (hM y)
      _ = Real.exp M * Fintype.card Y := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  · intro y' hy'
    exact ((structured_m3n_svmstruct_surrogate_bound Φ L hL0 hLd w x yi y' hy').1).trans h1
