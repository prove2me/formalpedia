-- Prove2me | solution 1 for BoundedPrimeGap.M_50_1_25_v2
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T16:40:59.109208+00:00
-- url     : https://prove2.me/submissions/fe5a8007-af79-4956-b228-5082e1481c10

import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2

open BoundedPrimeGap MeasureTheory

/-- In the published model the outer integrand is constant along the coordinate
already integrated out. Lebesgue volume on that coordinate is infinite. -/
private theorem marginal_zero {n : ℕ} (ε : ℝ) (i : Fin (n + 1))
    (F : (Fin (n + 1) → ℝ) → ℝ) : integralJ ε i F = 0 := by
  classical
  let g (t : Fin (n + 1) → ℝ) : ℝ :=
    if (∀ j, j ≠ i → 0 ≤ t j) ∧ (∑ j ∈ Finset.univ.erase i, t j) ≤ 1 - ε then
      (∫ s : ℝ, F (Function.update t i s)) ^ 2 else 0
  have invariant (t : Fin (n + 1) → ℝ) :
      g (Function.update t i 0) = g t := by
    have hpos : (∀ j, j ≠ i → 0 ≤ Function.update t i 0 j) ↔
        (∀ j, j ≠ i → 0 ≤ t j) := by
      constructor <;> intro h j hj <;> simpa only [Function.update_of_ne hj] using h j hj
    have hsum : (∑ j ∈ Finset.univ.erase i, Function.update t i 0 j) =
        ∑ j ∈ Finset.univ.erase i, t j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
    simp only [g, hpos, hsum, Function.update_idem]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  let f (y : Fin n → ℝ) := g (i.insertNth (α := fun _ => ℝ) 0 y)
  change (∫ t, g t) = 0
  calc
    _ = ∫ t, f (e t).2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      change g t = g (i.insertNth 0 (i.removeNth t))
      rw [Fin.insertNth_removeNth, invariant]
    _ = ∫ z : ℝ × (Fin n → ℝ), f z.2 :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).integral_comp'
        (fun z => f z.2)
    _ = 0 := by
      rw [Measure.volume_eq_prod, integral_fun_snd]
      simp [measureReal_def]

private theorem functional_zero (n : ℕ) (ε : ℝ) : M (n + 1) ε = 0 := by
  unfold M
  let S := {r : ℝ | ∃ F : (Fin (n + 1) → ℝ) → ℝ,
    (∀ t, t ∉ simplex (1 + ε) (n + 1) → F t = 0) ∧ integralI F ≠ 0 ∧
    r = (∑ i : Fin (n + 1), integralJ ε i F) / integralI F}
  change sSup S = 0
  have hS : S ⊆ {0} := by
    rintro r ⟨F, _, _, hr⟩
    simpa only [marginal_zero, Finset.sum_const_zero, zero_div, Set.mem_singleton_iff] using hr
  rcases Set.subset_singleton_iff_eq.mp hS with h | h <;> simp [h, Real.sSup_empty]

theorem solution : ¬ ((4.0043 : ℝ) < M 50 (1 / 25 : ℝ)) := by
  rw [functional_zero 49]
  norm_num
