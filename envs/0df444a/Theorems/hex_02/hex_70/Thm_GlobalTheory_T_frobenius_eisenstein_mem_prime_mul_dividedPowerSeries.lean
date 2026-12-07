-- Prove2me | Theorems.hex_02.hex_70.Thm_GlobalTheory_T_frobenius_eisenstein_mem_prime_mul_dividedPowerSeries
-- name    : GlobalTheory.T.frobenius_eisenstein_mem_prime_mul_dividedPowerSeries
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:23.766396+00:00
-- url     : https://prove2.me/theorems/02702f82-1794-5fd9-a285-9cca33273225
-- title:
--   T: frobenius eisenstein mem prime mul divided Power Series
-- statement:
--   The T construction uses the frobenius eisenstein mem prime mul divided Power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEisensteinMemPrimeMulDividedPowerSeriesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEisensteinMemPrimeMulDividedPowerSeriesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bb.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEisensteinMemPrimeMulDividedPowerSeries
import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_65.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEisensteinMemPrimeMulDividedPowerSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_eisenstein_mem_prime_mul_dividedPowerSeries : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O), ∃ B ∈ SdSet t K e, inclS t K (frobS l a (eis l a e)) = (l : ZMod a → K⟦X⟧) * B := by sorry
