-- Prove2me | Theorems.hex_1f.hex_d2.Thm_GlobalTheory_ExportSeries_dU_mul
-- name    : GlobalTheory.ExportSeries.dU_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:10.843145+00:00
-- url     : https://prove2.me/theorems/1fd289b8-4bc7-59ff-bca9-15e81f203b86
-- title:
--   Export Series: d U mul
-- statement:
--   The Export Series construction uses the d U mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivOfNotLinearIndependent.lean#L118-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivOfNotLinearIndependent.lean#L118-L137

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

theorem GlobalTheory.ExportSeries.dU_mul (β : DetBases k r n) (U : Planes k r n) (g : Matrix (Fin r) (Fin r) k) (y : Matrix (Fin r) (Fin n) k) :
    dU β U (g * y) = g.det * dU β U y := by sorry
