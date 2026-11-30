-- Prove2me | solution 1 for AvramDividend.BailOut.scale_zero_of_bv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:54:23.222131+00:00
-- url     : https://prove2.me/submissions/9ea6838e-43b4-4a62-8f31-83806516d42c

import Mathlib
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Theorems.hex_62.hex_0d.Thm_AvramDividend_BailOut_classical_bridge
import Theorems.hex_90.hex_d3.Thm_AvramDividend_Classical_bv_scale_renewal_derivative_lower_package

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {𝓕 : MeasureTheory.Filtration NNReal mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (hBV : Lv.triplet.BoundedVariation) :
    0 < Lv.triplet.drift ∧ W 0 = 1 / Lv.triplet.drift := by
  obtain ⟨L, -, -, -, -, -, hBViff, hdr, hSt, -, -, -, hSc⟩ :=
    AvramDividend.BailOut.classical_bridge Lv
  have hLs := hSt hL
  have hLW := hSc q W hq.le hW
  have hLBV : L.BoundedVariation := hBViff.2 hBV
  have hd : 0 < L.drift := by
    by_contra h
    push Not at h
    exact hLs.1 ⟨hLBV, Or.inl h⟩
  have hW0 := (AvramDividend.Classical.bv_scale_renewal_derivative_lower_package L hLs q hq W hLW hLBV).1
  rw [hdr] at hd hW0
  exact ⟨hd, hW0⟩
