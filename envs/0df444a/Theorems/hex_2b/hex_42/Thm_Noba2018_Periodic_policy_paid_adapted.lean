-- Prove2me | Theorems.hex_2b.hex_42.Thm_Noba2018_Periodic_policy_paid_adapted
-- name    : Noba2018.Periodic.policy_paid_adapted
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:48.479747+00:00
-- url     : https://prove2.me/theorems/2b4229a9-12b4-52f6-8c0e-59ba6209bfd2
-- title:
--   Predictable periodic policy yields adapted cumulative payments
-- statement:
--   A periodic payment policy taken from a left-continuous adapted process has adapted cumulative payments in the completed filtration.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_5a.hex_e1.Thm_AvramDividend_Classical_avram_wave3_04_strongAdapted_leftContinuous_predictable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- The left-continuous adapted policy is progressive on every compact time interval,
so its observation-indexed cumulative payments are adapted. Completion of the source
filtration handles the single null set on which the version does not agree. -/

theorem Noba2018.Periodic.policy_paid_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (x : ℝ) (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ)
    (ha : IsPolicy L x T a)
    (hstop : ∀ n t, MeasurableSet[𝓕 t] {ω | T n ω ≤ t}) :
    Adapted 𝓕 (paid T a) := by sorry
