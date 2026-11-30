-- Prove2me | Theorems.hex_43.hex_8c.Thm_GlobalTheory_DualWeyl_Repro_rowAct_diagonal_repr
-- name    : GlobalTheory.DualWeyl.Repro.rowAct_diagonal_repr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:55:22.274816+00:00
-- url     : https://prove2.me/theorems/438c495b-0dbb-52f8-a6a8-6ceab0763918
-- title:
--   Repro: row Act diagonal repr
-- statement:
--   The Repro construction uses the row Act diagonal repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylExtremalReproducingNormSqOne.lean#L47-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylExtremalReproducingNormSqOne.lean#L47-L69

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

theorem GlobalTheory.DualWeyl.Repro.rowAct_diagonal_repr {k : nabla la ℂ}
    (hk : ∀ f : nabla la ℂ, form la f.1 k.1 = evalAt 1 f.1) (t : Fin N → ℂ) (ht : ∀ a, ‖t a‖ = 1) :
    Formalism.GradedWeylDivisibility.rowAct ℂ (Matrix.diagonal t) k.1 = (∏ a, t a ^ la a) • k.1 := by sorry
