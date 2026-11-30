-- Prove2me | Theorems.hex_47.hex_50.Thm_GlobalTheory_ExportSeries_univ_of_not_linearIndependent
-- name    : GlobalTheory.ExportSeries.univ_of_not_linearIndependent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:27:59.147477+00:00
-- url     : https://prove2.me/theorems/4750ed27-6885-59c9-87fd-69669bd33b18
-- title:
--   Export Series: univ of not linear Independent
-- statement:
--   The Export Series construction uses the univ of not linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivOfNotLinearIndependent.lean#L219-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivOfNotLinearIndependent.lean#L219-L229

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.ExportSeries
variable {k : Type} [Field k] {r n : ℕ}
variable [Finite k] {C : Type} [AddCommGroup C]

theorem GlobalTheory.ExportSeries.univ_of_not_linearIndependent (β : DetBases k r n) (κ : kˣ →* Multiplicative C) {y : Matrix (Fin r) (Fin n) k}
    (h : ¬ LinearIndependent k y.row) : univ β κ y = 0 := by sorry
