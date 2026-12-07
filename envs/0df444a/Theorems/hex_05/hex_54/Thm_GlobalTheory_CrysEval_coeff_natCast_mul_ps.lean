-- Prove2me | Theorems.hex_05.hex_54.Thm_GlobalTheory_CrysEval_coeff_natCast_mul_ps
-- name    : GlobalTheory.CrysEval.coeff_natCast_mul_ps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:23.783533+00:00
-- url     : https://prove2.me/theorems/0554bcd9-6812-5144-812d-f30a538e29d1
-- title:
--   Crys Eval: coeff nat Cast mul ps
-- statement:
--   The Crys Eval construction uses the coeff nat Cast mul ps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvdPolyEvaluationOfMemDividedTwoVariableSet.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvdPolyEvaluationOfMemDividedTwoVariableSet.lean#L9-L11

import Mathlib
import Definitions.hex_b4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomExtDense
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdPolyEvaluationOfMemDividedTwoVariableSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism GlobalTheory.CrysEval
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysEval

theorem GlobalTheory.CrysEval.coeff_natCast_mul_ps {R : Type} [CommRing R] (n i : ℕ) (f : R⟦X⟧) :
    coeff i ((n : R⟦X⟧) * f) = n * coeff i f := by sorry
