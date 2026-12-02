-- Prove2me | solution 1 for DeGiorgi.C_DeGiorgiSmallness_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:35:22.317834+00:00
-- url     : https://prove2.me/submissions/8a06e388-0a25-4979-bdd6-062aac0434db

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) :
    C_DeGiorgiSmallness d (K * t) =
      C_DeGiorgiSmallness d K * t ^ ((d : ℝ) / 4) := by
  rw [C_DeGiorgiSmallness, C_DeGiorgiSmallness]
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (6 + 8 / (d : ℝ)) := by
    positivity
  have hKt_nonneg : 0 ≤ K * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) := by
    exact mul_nonneg hK hpow_nonneg
  calc
    (((K * t) * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4)) *
            (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8)
            = (((K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) * t) ^ ((d : ℝ) / 4)) *
                (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8) := by
            congr 1
            ring_nf
    _ = ((K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4) *
            t ^ ((d : ℝ) / 4)) *
            (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8) := by
            rw [Real.mul_rpow hKt_nonneg ht]
    _ = (((K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4)) *
          (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8)) *
          t ^ ((d : ℝ) / 4) := by
            ring
end DeGiorgi
