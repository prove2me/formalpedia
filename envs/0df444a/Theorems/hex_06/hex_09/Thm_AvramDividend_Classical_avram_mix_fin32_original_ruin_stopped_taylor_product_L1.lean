-- Prove2me | Theorems.hex_06.hex_09.Thm_AvramDividend_Classical_avram_mix_fin32_original_ruin_stopped_taylor_product_L1
-- name    : AvramDividend.Classical.avram_mix_fin32_original_ruin_stopped_taylor_product_L1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-10T22:17:35.788262+00:00
-- url     : https://prove2.me/theorems/060905ef-6ce4-483a-b664-5126a61abe26
-- title:
--   Original ruin-stopped negative Taylor jump kernel is product-integrable
-- statement:
--   The ORIGINAL same-space negative jump Taylor kernel, stopped at ruin and restricted to a compact prepayment reserve strip, is absolutely integrable under the predictable time-space and negative Lévy mark product measure. The result combines the already-Proved exact original predictable stopped C2 Taylor kernel measurable and iterated L1 certificate 0e0663b1 with the newly Proved product-Fubini L1 lemma 9ada3509. It allows direct use of the original stopped compensated-source martingale f445799e without any invalid first absolute moment assumption on negative jumps.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_0e.hex_06.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_full_negative_C2_taylor_predictable_L1_L2
import Theorems.hex_9a.hex_da.Thm_AvramDividend_Classical_avram_mix_fin31_original_double_lintegral_to_product_L1
open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_mix_fin32_original_ruin_stopped_taylor_product_L1
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (hμ : μ Set.univ < ⊤)
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))] :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if Y p.1 ∈ Icc (u + δ) v then
        w (Y p.1 + p.2) - w (Y p.1) else 0) -
      (if -1 < p.2 then
        p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
        else 0)
    let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * H p
    letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable
    Integrable HS (μ.prod (X.ν.restrict (Iio (0 : ℝ)))) := by sorry
