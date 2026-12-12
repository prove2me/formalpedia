-- Prove2me | solution 2 for QuantumMetrologyGeometry.qfi_variance_spectral_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:33:04.238435+00:00
-- url     : https://prove2.me/submissions/5d2e58ff-91c1-4c1f-a278-fd2accdf95cf

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
import Theorems.hex_de.hex_7e.Thm_QuantumMetrologyGeometry_intAbs_nonneg
import Theorems.hex_c9.hex_56.Thm_QuantumMetrologyGeometry_spectral_asymmetry_monotone_bound

open QuantumMetrologyGeometry

theorem solution
    (pmin pmax : Int) (hp0 : 0 ≤ pmin) :
    ∀ l : List (Int × Int × Int), allSpectralValid pmin pmax l →
      sumWeightedSqDiff l * ((pmax + pmin) * (pmax + pmin)) ≤
      (pmax - pmin) * (pmax - pmin) * sumWeightedSqSum l
  | [], _ => by simp [sumWeightedSqDiff, sumWeightedSqSum]
  | (w, pj, pk) :: rest, ⟨hw, h1, h2, h3, h4, hrest⟩ => by
      simp only [sumWeightedSqDiff, sumWeightedSqSum]
      have ih := solution pmin pmax hp0 rest hrest
      have hlin := spectral_asymmetry_monotone_bound pmin pmax pj pk hp0 h1 h2 h3 h4
      have hlhs0 : 0 ≤ intAbs (pj - pk) * (pmax + pmin) :=
        Int.mul_nonneg (intAbs_nonneg (pj - pk)) (by omega)
      have hrhs0 : 0 ≤ (pmax - pmin) * (pj + pk) :=
        Int.mul_nonneg (by omega) (by omega)
      have hsq_step :
          (intAbs (pj - pk) * (pmax + pmin)) * (intAbs (pj - pk) * (pmax + pmin)) ≤
          ((pmax - pmin) * (pj + pk)) * ((pmax - pmin) * (pj + pk)) := by
        have hstep1 := Int.mul_le_mul_of_nonneg_left hlin hlhs0
        have hstep2 := Int.mul_le_mul_of_nonneg_right hlin hrhs0
        omega
      have habs_sq : intAbs (pj - pk) * intAbs (pj - pk) = (pj - pk) * (pj - pk) := by
        unfold intAbs
        split <;> grind
      have hsq_entry :
          (pj - pk) * (pj - pk) * ((pmax + pmin) * (pmax + pmin)) ≤
          (pmax - pmin) * (pmax - pmin) * ((pj + pk) * (pj + pk)) := by
        have hL :
            (intAbs (pj - pk) * (pmax + pmin)) * (intAbs (pj - pk) * (pmax + pmin)) =
            (intAbs (pj - pk) * intAbs (pj - pk)) * ((pmax + pmin) * (pmax + pmin)) := by grind
        have hR :
            ((pmax - pmin) * (pj + pk)) * ((pmax - pmin) * (pj + pk)) =
            (pmax - pmin) * (pmax - pmin) * ((pj + pk) * (pj + pk)) := by grind
        rw [hL, habs_sq, hR] at hsq_step
        exact hsq_step
      have hw_entry :
          w * ((pj - pk) * (pj - pk) * ((pmax + pmin) * (pmax + pmin))) ≤
          w * ((pmax - pmin) * (pmax - pmin) * ((pj + pk) * (pj + pk))) :=
        Int.mul_le_mul_of_nonneg_left hsq_entry hw
      have hdistL :
          (w * ((pj - pk) * (pj - pk)) + sumWeightedSqDiff rest) * ((pmax + pmin) * (pmax + pmin)) =
          w * ((pj - pk) * (pj - pk) * ((pmax + pmin) * (pmax + pmin))) +
          sumWeightedSqDiff rest * ((pmax + pmin) * (pmax + pmin)) := by grind
      have hdistR :
          (pmax - pmin) * (pmax - pmin) * (w * ((pj + pk) * (pj + pk)) + sumWeightedSqSum rest) =
          w * ((pmax - pmin) * (pmax - pmin) * ((pj + pk) * (pj + pk))) +
          (pmax - pmin) * (pmax - pmin) * sumWeightedSqSum rest := by grind
      omega
