-- Prove2me | Theorems.hex_13.hex_08.Thm_GlobalTheory_fderiv_fderiv_apply_symm_of_eventually_differentiableAt
-- name    : GlobalTheory.fderiv_fderiv_apply_symm_of_eventually_differentiableAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:26:43.8232+00:00
-- url     : https://prove2.me/theorems/1308cb4f-53b6-44c1-aaed-c04379397d7e
-- title:
--   Global Theory: fderiv fderiv apply symm of eventually differentiable At
-- statement:
--   The Global Theory construction uses the fderiv fderiv apply symm of eventually differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondDerivativeHolomorphicSymm.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondDerivativeHolomorphicSymm.lean#L38-L54

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_80.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondDerivativeHolomorphicSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.fderiv_fderiv_apply_symm_of_eventually_differentiableAt
    {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    (φ : E' → E) (b v w : E') (h : ∀ᶠ c in 𝓝 b, DifferentiableAt ℂ φ c) :
    fderiv ℂ (fun c => fderiv ℂ φ c v) b w = fderiv ℂ (fun c => fderiv ℂ φ c w) b v := by sorry
