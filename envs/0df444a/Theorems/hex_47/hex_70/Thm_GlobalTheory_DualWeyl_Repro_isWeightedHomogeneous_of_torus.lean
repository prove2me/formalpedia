-- Prove2me | Theorems.hex_47.hex_70.Thm_GlobalTheory_DualWeyl_Repro_isWeightedHomogeneous_of_torus
-- name    : GlobalTheory.DualWeyl.Repro.isWeightedHomogeneous_of_torus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:07:36.214271+00:00
-- url     : https://prove2.me/theorems/47700e79-cf18-4305-9bf7-e34a64dd7050
-- title:
--   Repro: is Weighted Homogeneous of torus
-- statement:
--   The Repro construction uses the is Weighted Homogeneous of torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylExtremalReproducingNormSqOne.lean#L71-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylExtremalReproducingNormSqOne.lean#L71-L97

import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylExtremalReproducingNormSqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DualWeyl MvPolynomial NumberField MeasureTheory
open scoped Matrix ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.DualWeyl GlobalTheory.DualWeyl.Repro
variable {N : ℕ} {la : Fin N → ℕ}

theorem GlobalTheory.DualWeyl.Repro.isWeightedHomogeneous_of_torus {f : Pol N ℂ}
    (h : ∀ t : Fin N → ℂ, (∀ a, ‖t a‖ = 1) →
      Formalism.GradedWeylDivisibility.rowAct ℂ (Matrix.diagonal t) f = (∏ a, t a ^ la a) • f) :
    IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.rowW N N) f la := by sorry
