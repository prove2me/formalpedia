-- Prove2me | Theorems.hex_35.hex_2f.Thm_GlobalTheory_LastStep_mm_mul_int
-- name    : GlobalTheory.LastStep.mm_mul_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T00:37:00.778795+00:00
-- url     : https://prove2.me/theorems/352fdfe7-8d24-4021-9851-8b303cfd02a8
-- title:
--   Last Step: mm mul int
-- statement:
--   The Last Step construction uses the mm mul int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/IndependentModFirstCoeffChainLastStep.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/IndependentModFirstCoeffChainLastStep.lean#L13-L17

import Mathlib
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_CharacteristicFromRanks
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TwoMulChainStartIndexAddOneOfOdd
import Definitions.hex_74.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PowAdditiveAndRoots
import Definitions.hex_32.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IndependentModFirstCoeffChainLastStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.MainTerm Classical GlobalTheory.FrobRoot
open GlobalTheory GlobalTheory.LastStep

theorem GlobalTheory.LastStep.mm_mul_int {C : Type} [Field C] {V : VF C} {a b : C} (ha : V.MM a) (hb : V.Ge 0 b) :
    V.MM (a * b) := by sorry
