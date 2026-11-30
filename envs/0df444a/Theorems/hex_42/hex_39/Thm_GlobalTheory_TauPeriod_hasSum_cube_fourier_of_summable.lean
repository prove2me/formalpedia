-- Prove2me | Theorems.hex_42.hex_39.Thm_GlobalTheory_TauPeriod_hasSum_cube_fourier_of_summable
-- name    : GlobalTheory.TauPeriod.hasSum_cube_fourier_of_summable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:32:45.585307+00:00
-- url     : https://prove2.me/theorems/42392ee6-278e-5f0f-8f67-d0566b5c8b01
-- title:
--   Tau Period: has Sum cube fourier of summable
-- statement:
--   The Tau Period construction uses the has Sum cube fourier of summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumFourierSeriesOfExpDecay.lean#L12-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumFourierSeriesOfExpDecay.lean#L12-L75

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_ed.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumFourierSeriesOfExpDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod

theorem GlobalTheory.TauPeriod.hasSum_cube_fourier_of_summable {g : ℕ} {A : (Fin g → ℝ) → ℂ} (hc : Continuous A)
    (hA : ∀ (i : Fin g) x, A (x + Pi.single i 1) = A x)
    (hs : Summable fun m : Fin g → ℤ => ∫ x in Set.Icc (0 : Fin g → ℝ) 1,
      A x * cexp (-(2 * Real.pi * I) * ∑ i, (m i : ℂ) * (x i : ℂ))) (y : Fin g → ℝ) :
    HasSum (fun m : Fin g → ℤ => (∫ x in Set.Icc (0 : Fin g → ℝ) 1,
      A x * cexp (-(2 * Real.pi * I) * ∑ i, (m i : ℂ) * (x i : ℂ))) *
        cexp (2 * Real.pi * I * ∑ i, (m i : ℂ) * (y i : ℂ))) (A y) := by sorry
