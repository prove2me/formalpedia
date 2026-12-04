-- Prove2me | solution 1 for nonlatticeRenewalInfiniteMeanBlackwellV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:07:25.481026+00:00
-- url     : https://prove2.me/submissions/1d8c3cc3-cf9b-44f8-9184-ca57a7336d44

import Mathlib
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Theorems.hex_4a.hex_5a.Thm_infinitePositiveMeanSuppliesSupportAndInfiniteTailV1
import Theorems.hex_c9.hex_a3.Thm_triangularRenewalSmoothingProvidesBoundedTailAndHarmonicProfilesV1
import Theorems.hex_c9.hex_43.Thm_boundedEventuallyRenewalHarmonicProfileVanishesAtInfiniteMeanV1
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    (A : Measure ℝ) [IsProbabilityMeasure A]
    (hSupport : A (Iio 0) = 0) (hNonLattice : Kyprianou.Ch05.NonLatticeMeasure A)
    (hMean : (∫⁻ y, ENNReal.ofReal y ∂A) = ⊤) :
    ∀ l : ℝ, 0 < l →
      Tendsto (fun x => ((Kyprianou.Ch05.renewalMeasure A) (Ioc x (x+l))).toReal)
        atTop (𝓝 0) := by
  intro l hl
  obtain ⟨⟨a,ha,has⟩,hInf⟩ := infinitePositiveMeanSuppliesSupportAndInfiniteTailV1 A hMean
  obtain ⟨Z,c,C,K,hc,hC,hform,hUC,hB,hwin,hH,hK,hTest⟩ :=
    triangularRenewalSmoothingProvidesBoundedTailAndHarmonicProfilesV1 A hSupport hMean l hl
  have hAnt : Antitone (fun s : ℝ => A (Ioi s)) := fun _ _ h => measure_mono (Ioi_subset_Ioi h)
  have hLim := boundedEventuallyRenewalHarmonicProfileVanishesAtInfiniteMeanV1 A a ha has
    (fun s : ℝ => A (Ioi s)) hAnt (measure_ne_top A _) hInf Z hUC hB hH K hK hTest
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) hwin (by simpa using hLim.const_mul C)
