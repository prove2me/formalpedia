-- Prove2me | Theorems.hex_1b.hex_38.Thm_Formalism_InvariantFactorPaths_G7_TwoVariableSwapLemmas_swap_two_de_s
-- name    : Formalism.InvariantFactorPaths.G7.TwoVariableSwapLemmas.swap_two_de_s
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:34:04.781924+00:00
-- url     : https://prove2.me/theorems/1b389ba3-6273-4063-9fd6-544b1f1c689c
-- title:
--   Two Variable Swap Lemmas: swap two de s
-- statement:
--   The Two Variable Swap Lemmas construction uses the swap two de s property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ScalingSwapLemmas.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ScalingSwapLemmas.lean#L81-L84

import Mathlib
import Definitions.hex_6e.hex_98.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FirstDeriv
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_d6.hex_80.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_ScalingSwapLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7.TwoVariableSwapLemmas
open MvPowerSeries
variable {K : Type} [Field K]

theorem Formalism.InvariantFactorPaths.G7.TwoVariableSwapLemmas.swap_two_de_s {p : ℕ} (hp : p ≠ 0) (σ : K →+* K) (G : MvPowerSeries (Fin 2) K) :
    DeS p σ (swap2 G) = swap2 (DeS p σ G) := by sorry
