-- Prove2me | Theorems.hex_37.hex_6e.Thm_UpperTheory_Cb_Mark_conj_comp
-- name    : UpperTheory.Cb.Mark.conj_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T17:39:28.596883+00:00
-- url     : https://prove2.me/theorems/376e1e74-0287-56fb-9f1d-98c62e67b71c
-- title:
--   Mark: conj comp
-- statement:
--   The Mark construction uses the conj comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ComplexCountRegularMarkedPoints.lean#L422-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ComplexCountRegularMarkedPoints.lean#L422-L425

import Mathlib
import Definitions.hex_cf.hex_c7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MarkWeightedFixedPointEqDefinitePairOdd
import Definitions.hex_89.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSummandEqTermOfAOne
import Definitions.hex_d8.hex_45.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ComplexCountRegularMarkedPoints
import Theorems.hex_85.hex_14.Thm_Formalism_MainNotions_LocalOrbitGerms_grp
import Theorems.hex_3b.hex_27.Thm_QPK_conj_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.RootSumWeights GlobalTheory.CxUnfold
open scoped TensorProduct Classical
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Mark
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p} {v : InfinitePlace G.F} {β : G.Cˣ}
open GlobalTheory.LKCx.Regroup

theorem UpperTheory.Cb.Mark.conj_comp {B : G.Cˣ} {a b g : grp G B} (h : g * a * g⁻¹ = b) :
    (g : G.Cˣ × ℚˣ).1 * (a : G.Cˣ × ℚˣ).1 * (g : G.Cˣ × ℚˣ).1⁻¹ = (b : G.Cˣ × ℚˣ).1 := by sorry
