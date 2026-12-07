-- Prove2me | Theorems.hex_09.hex_a7.Thm_GlobalTheory_T_frobenius_maps_dividedPowerSeriesGeneratorSet
-- name    : GlobalTheory.T.frobenius_maps_dividedPowerSeriesGeneratorSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:26:56.048402+00:00
-- url     : https://prove2.me/theorems/09a74d3a-fdeb-5179-a8f5-08726289363b
-- title:
--   T: frobenius maps divided Power Series Generator Set
-- statement:
--   The T construction uses the frobenius maps divided Power Series Generator Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusMapsDividedPowerSeriesGeneratorSetStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusMapsDividedPowerSeriesGeneratorSetStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMapsDividedPowerSeriesGeneratorSet
import Definitions.hex_4e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CstSApply
import Definitions.hex_45.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMapsDividedPowerSeriesGeneratorSetStatement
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

theorem GlobalTheory.T.frobenius_maps_dividedPowerSeriesGeneratorSet : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O), ∀ F ∈ SdSet t K e, frobTot K a l F ∈ SdSet t K e := by sorry
