-- Prove2me | Theorems.hex_39.hex_07.Thm_GlobalTheory_CharLogOfChar_subst_zero_fun
-- name    : GlobalTheory.CharLogOfChar.subst_zero_fun
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T15:59:24.113796+00:00
-- url     : https://prove2.me/theorems/390744dc-c3f4-5020-88ad-6e76740e2674
-- title:
--   Char Log Of Char: subst zero fun
-- statement:
--   The Char Log Of Char construction uses the subst zero fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartCharacterIsLogarithm.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartCharacterIsLogarithm.lean#L25-L36

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_29.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartCharacterIsLogarithm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharLogOfChar
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth GlobalTheory.FormalCalc
variable {C : Type} [Field C]

theorem GlobalTheory.CharLogOfChar.subst_zero_fun {σ τ : Type} [Finite σ] (f : MvPowerSeries σ C) :
    subst (fun _ : σ => (0 : MvPowerSeries τ C)) f = MvPowerSeries.C (constantCoeff f) := by sorry
