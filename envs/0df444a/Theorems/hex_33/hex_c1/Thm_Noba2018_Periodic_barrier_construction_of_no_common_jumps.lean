-- Prove2me | Theorems.hex_33.hex_c1.Thm_Noba2018_Periodic_barrier_construction_of_no_common_jumps
-- name    : Noba2018.Periodic.barrier_construction_of_no_common_jumps
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:40:59.517477+00:00
-- url     : https://prove2.me/theorems/33c1e086-4a6f-501c-ae2e-aa431f53a58b
-- title:
--   Periodic barrier admissibility with no common jumps
-- statement:
--   Take the left limit of the adapted reserve and clip its excess over the barrier to obtain the predictable payment-rate process, using continuity at observations.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e6.hex_81.Thm_Noba2018_Periodic_barrier_record_payment_geometry
import Theorems.hex_74.hex_c5.Thm_Noba2018_Periodic_barrier_paid_adapted
import Theorems.hex_ff.hex_9f.Thm_Noba2018_Periodic_paid_path_geometry
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_4a.hex_78.Thm_AvramDividend_Classical_avram_wave3_04_stronglyAdapted_leftLim_of_exists_leftLimits
import Theorems.hex_ed.hex_80.Thm_AvramDividend_Classical_avram_wave3_04_leftLim_leftContinuous_of_exists_leftLimits
import Theorems.hex_5a.hex_e1.Thm_AvramDividend_Classical_avram_wave3_04_strongAdapted_leftContinuous_predictable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem Noba2018.Periodic.barrier_construction_of_no_common_jumps {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hClockCont : ∀ᵐ ω ∂P, ∀ n, ContinuousAt (fun t => L.X t ω) (T n ω))
    (hstop : ∀ n t, MeasurableSet[𝓕 t] {ω | T n ω ≤ t})
    (hXeval : ∀ n : ℕ, Measurable (fun ω => L.X (T n ω) ω))
    (x b : ℝ) (hb : 0 ≤ b) :
    IsPolicy L x T (barrierPayments L x b T) ∧
    (∀ ω n, barrierPayments L x b T n ω = max 0
      (available L x T (barrierPayments L x b T) n ω-b)) ∧
    (∀ ω n, reserve L x T (barrierPayments L x b T) (T n ω) ω =
      min b (available L x T (barrierPayments L x b T) n ω)) := by sorry
