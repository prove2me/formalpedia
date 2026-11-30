-- Prove2me | Theorems.hex_19.hex_7d.Thm_GlobalTheory_CompanionTheory_PeriodLimit_coord_eq
-- name    : GlobalTheory.CompanionTheory.PeriodLimit.coord_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:19:43.293608+00:00
-- url     : https://prove2.me/theorems/197dc4f0-320b-4342-9de9-9054fde4b97a
-- title:
--   Period Limit: coord eq
-- statement:
--   The Period Limit construction uses the coord eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L22-L37

import Mathlib
import Definitions.hex_98.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MulVecEqZeroOfPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PeriodLimit

theorem GlobalTheory.CompanionTheory.PeriodLimit.coord_eq {a g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (B : Fin a → Matrix (Fin g) (Fin g) ℤ)
    (l : Fin a → ℂ) (v : Fin g → ℤ) (k : Fin g) :
    2 * Real.pi * Complex.I * (((T + ∑ j, (l j / (2 * Real.pi * Complex.I)) •
        (B j).map (fun x : ℤ => (x : ℂ))) *ᵥ (fun k => (v k : ℂ))) k)
      = 2 * Real.pi * Complex.I * (T *ᵥ (fun k => (v k : ℂ))) k
        + ∑ j, (((B j *ᵥ v) k : ℤ) : ℂ) * l j := by sorry
