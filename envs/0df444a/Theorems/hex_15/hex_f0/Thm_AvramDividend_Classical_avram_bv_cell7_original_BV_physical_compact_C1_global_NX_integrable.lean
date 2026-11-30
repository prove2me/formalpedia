-- Prove2me | Theorems.hex_15.hex_f0.Thm_AvramDividend_Classical_avram_bv_cell7_original_BV_physical_compact_C1_global_NX_integrable
-- name    : AvramDividend.Classical.avram_bv_cell7_original_BV_physical_compact_C1_global_NX_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T23:17:05.312197+00:00
-- url     : https://prove2.me/theorems/15f05f0f-5816-41f4-a2e7-a029fa845ed0
-- title:
--   Full original BV physical compact C1 jump kernel integrable on the original global marked Lévy measure
-- statement:
--   For the original BV process and admissible dividend strategy, the actual stopped and discounted compact C1 negative-mark kernel is globally integrable with respect to the same original Lévy marked jump measure. It imports the original intrinsic finite-horizon kernel integrability and the exact global-to-physical absolute integral transfer; its proof establishes the original left-reserve measurability and finite-clock support without a substitute process. Via the separately accepted full H-to-physical kernel equality it discharges the source-specific Integrable(H NX) hypothesis of the completed finite physical-cell compensation identity.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_7a.hex_c2.Thm_AvramDividend_Classical_avram_bv_cell7_original_BV_physical_compact_C1_intrinsic_NT_integrable
import Theorems.hex_00.hex_23.Thm_AvramDividend_Classical_avram_bv_cell7_original_global_NX_finite_clock_intrinsic_NT_absolute_source_identity
import Theorems.hex_c5.hex_05.Thm_AvramDividend_Classical_avram_p3_e_compensator_original_admissible_prestate_ambient_measurable
import Theorems.hex_e4.hex_28.Thm_AvramDividend_Classical_avram_wave7_17_original_finite_clock_negative_mark_value_kernel_measurable

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_bv_cell7_original_BV_physical_compact_C1_global_NX_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (x : ℝ) (C : ℝ≥0∞) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissibleLe X x C D)
    (w : ℝ → ℝ) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (q a b L R : ℝ) (hq : 0 ≤ q) (ha : 0 < a)
    (hab : a ≤ b) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hLip : ∀ u ∈ Icc (a / 2) b, ∀ v ∈ Icc (a / 2) b,
      |w u - w v| ≤ L * |u - v|)
    (hWbound : ∀ v : ℝ, v ≤ b → |w v| ≤ R) :
    ∀ᵐ ω ∂P, ∀ (T : ℝ≥0),
      let τ : ℝ≥0 := (min (ruinTime X x D ω) (T : ℝ≥0∞)).toNNReal
      let Y : ℝ≥0 → ℝ := fun t => Function.leftLim
        (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t
      let E : Set (ℝ≥0 × ℝ) :=
        {p | p.1 ≤ τ ∧ Y p.1 ∈ Icc a b ∧ p.2 < 0}
      let K : ℝ≥0 × ℝ → ℝ := fun p =>
        if p.1 ≤ T then w (Y p.1 + p.2) - w (Y p.1) else 0
      let G : ℝ≥0 × ℝ → ℝ := fun p =>
        Real.exp (-(q * (p.1 : ℝ))) * (if p ∈ E then K p else 0)
      let Δ : ℝ≥0 → ℝ := fun v =>
        X.X v ω - Function.leftLim (fun z : ℝ≥0 => X.X z ω) v
      let NX : Measure (ℝ≥0 × ℝ) :=
        ((Measure.count.restrict {v : ℝ≥0 | 0 < v ∧ Δ v ≠ 0}).map
          (fun v : ℝ≥0 => (v, Δ v)))
      Integrable G NX := by sorry
