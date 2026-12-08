-- Prove2me | Theorems.hex_36.hex_6f.Thm_Noba2018_Periodic_Bridges_deterministicZeroBarrierCash
-- name    : Noba2018.Periodic.Bridges.deterministicZeroBarrierCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:13:42.224546+00:00
-- url     : https://prove2.me/theorems/366fae72-a7de-51da-bf3a-64d7c0512076
-- title:
--   Exact deterministic zero-start classical barrier cash
-- statement:
--   A linear almost-sure running supremum and infinite ruin time give continuous discounted dividend value equal to the drift divided by the discount.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_6f.hex_85.Thm_AvramDividend_Classical_barrierStrategy_self_eq_runningSup
import Theorems.hex_f5.hex_16.Thm_AvramDividend_Classical_barrierStrategy_initial_dividendMeasure_atom_formula
import Theorems.hex_39.hex_b7.Thm_AvramDividend_Classical_runningSup_drift_prefix_discounted_stieltjes_eq_scaled_volume
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.deterministicZeroBarrierCash {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (hc : 0 ≤ L.drift)
    (hpath : ∀ᵐ w ∂P, (∀ t : ℝ≥0, runningSup L t w = L.drift * (t : ℝ)) ∧
      ruinTime L 0 (barrierStrategy L 0 0) w = ⊤) :
    dividendValue L q 0 (barrierStrategy L 0 0) = ENNReal.ofReal (L.drift/q) := by sorry
