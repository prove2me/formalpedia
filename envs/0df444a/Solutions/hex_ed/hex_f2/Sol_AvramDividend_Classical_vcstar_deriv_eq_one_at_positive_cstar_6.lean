-- Prove2me | solution 6 for AvramDividend.Classical.vcstar_deriv_eq_one_at_positive_cstar
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-23T10:07:31.374069+00:00
-- url     : https://prove2.me/submissions/6fafcd71-f44c-4750-9f8d-ac269fb86284

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_6b.hex_0b.Thm_AvramDividend_Classical_scaleFunction_contDiff_one
import Theorems.hex_8d.hex_72.Thm_AvramDividend_Classical_scaleFunction_tilted_positive_monotone
import Theorems.hex_75.hex_3d.Thm_AvramDividend_Classical_vcstar_deriv_one_of_three_branch_regularity

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hc : cstar W < ⊤) (hcpos : 0 < cstar W)
    (h_smooth : 0 < X.σ ∨ X.BoundedVariation ∨
      ContDiffOn ℝ 2 (vcstar W) (Ioi 0)) :
    deriv (vcstar W) (cstar W).toReal = 1 := by
  have hgauss : 0 < X.σ →
      ∃ φ : ℝ, 0 < φ ∧
        MonotoneOn (fun x : ℝ => Real.exp (-φ * x) * W x) (Ioi 0) := by
    intro _
    exact (scaleFunction_tilted_positive_monotone X hX q hq W hW).2
  have hbv : X.BoundedVariation →
      ContDiffOn ℝ 1 W (Ioi (0 : ℝ)) := by
    intro _
    exact scaleFunction_contDiff_one X hX q hq W hW
  exact vcstar_deriv_one_of_three_branch_regularity
    X hX q hq W hW hc hcpos h_smooth hgauss hbv
