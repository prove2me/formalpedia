-- Prove2me | Theorems.hex_1e.hex_31.Thm_P2M_GlobalTheory_isAlgebraic_int_eval_Hom_of_isAlgebraic_431deda7da55
-- name    : P2M_GlobalTheory_isAlgebraic_int_eval_Hom_of_isAlgebraic_431deda7da55
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:15:04.363569+00:00
-- url     : https://prove2.me/theorems/1e31a910-9722-5409-922c-11b10fa547d3
-- title:
--   P2 M Global Theory is Algebraic int eval Hom of is Algebraic 431deda7da55: P2 M Global Theory is Algebraic int eval Hom of is Algebraic 431deda7da55
-- statement:
--   The P2 M Global Theory is Algebraic int eval Hom of is Algebraic 431deda7da55 construction uses the P2 M Global Theory is Algebraic int eval Hom of is Algebraic 431deda7da55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsRingHomComplexOfCountableOfRelations.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsRingHomComplexOfCountableOfRelations.lean#L13-L22

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRingHomComplexCompEqOfCountable
import Definitions.hex_38.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRingHomComplexOfCountableOfRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory

theorem P2M_GlobalTheory_isAlgebraic_int_eval_Hom_of_isAlgebraic_431deda7da55 {σ : Type} (y : σ → ℂ)
    (hy : ∀ i, IsAlgebraic ℚ (y i)) (c : MvPolynomial σ ℤ) :
    IsAlgebraic ℤ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) y c) := by sorry

alias «GlobalTheory».«isAlgebraic_int_eval₂Hom_of_isAlgebraic» := P2M_GlobalTheory_isAlgebraic_int_eval_Hom_of_isAlgebraic_431deda7da55
