-- Prove2me | solution 1 for XerothNullConeChecks.integrated_clock_gibbs_trace
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:54:55.945344+00:00
-- url     : https://prove2.me/submissions/d576328b-119a-4317-bed7-91c1bd2e1978

import Mathlib

open MeasureTheory Set

theorem solution {ι : Type*} [Fintype ι] [Nonempty ι] (ℓ : ℝ)
    (u s : ι → ℝ) (hu : ∀ i, u i ∈ Icc 0 ℓ) :
    let Z := ∑ i, Real.exp (-s i)
    let mean := (∑ i, u i * Real.exp (-s i)) / Z
    (∫ x in Icc 0 ℓ, ∑ i, (Ici (u i)).indicator (fun _ => Real.exp (-s i)) x) =
      ∑ i, (ℓ - u i) * Real.exp (-s i) ∧
    (∑ i, (ℓ - u i) * Real.exp (-s i)) = Z * (ℓ - mean) := by
  classical
  dsimp only
  constructor
  · rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      have inter : Ici (u i) ∩ Icc 0 ℓ = Icc (u i) ℓ := by
        ext x
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hu i).1.trans h.1, h.2⟩⟩
      rw [integral_indicator_const _ measurableSet_Ici, measureReal_restrict_apply measurableSet_Ici,
        inter, Real.volume_real_Icc_of_le (hu i).2, smul_eq_mul]
    · intro i _
      exact (integrableOn_const (μ := volume) (s := Icc 0 ℓ) (measure_Icc_lt_top.ne)).indicator measurableSet_Ici
  · have hZ : 0 < ∑ i, Real.exp (-s i) := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hZ.ne']
#print axioms solution
