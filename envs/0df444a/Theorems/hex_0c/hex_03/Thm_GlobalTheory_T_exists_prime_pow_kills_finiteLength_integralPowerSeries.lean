-- Prove2me | Theorems.hex_0c.hex_03.Thm_GlobalTheory_T_exists_prime_pow_kills_finiteLength_integralPowerSeries
-- name    : GlobalTheory.T.exists_prime_pow_kills_finiteLength_integralPowerSeries
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:10:45.723266+00:00
-- url     : https://prove2.me/theorems/0c0378c3-e73b-4051-9aef-fda449b6f9e2
-- title:
--   T: exists prime pow kills finite Length integral Power Series
-- statement:
--   The T construction uses the exists prime pow kills finite Length integral Power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowKillsFiniteLengthIntegralPowerSeriStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowKillsFiniteLengthIntegralPowerSeriStatement.lean#L7-L8

import Mathlib
import Definitions.hex_09.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowKillsFiniteLengthIntegralPowerSeri
import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_e1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowKillsFiniteLengthIntegralPowerSeriStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_prime_pow_kills_finiteLength_integralPowerSeries : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] (Mo : Type) [AddCommGroup Mo] [Module (A O K) Mo], IsFiniteLength (A O K) Mo → ∃ m : ℕ, ∀ q : Mo, ((l : A O K) ^ m) • q = 0 := by sorry
