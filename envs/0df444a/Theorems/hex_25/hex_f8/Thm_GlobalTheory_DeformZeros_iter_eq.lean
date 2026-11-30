-- Prove2me | Theorems.hex_25.hex_f8.Thm_GlobalTheory_DeformZeros_iter_eq
-- name    : GlobalTheory.DeformZeros.iter_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:59:04.207199+00:00
-- url     : https://prove2.me/theorems/25f80a26-362e-4e2f-979e-04ebadf0af97
-- title:
--   Deform Zeros: iter eq
-- statement:
--   The Deform Zeros construction uses the iter eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeformMultipleZerosLinearFamily.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeformMultipleZerosLinearFamily.lean#L34-L38

import Mathlib
import Definitions.hex_e2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NewtonPowerSeriesSurjectiveLinearizationSolutionStatement
import Definitions.hex_dc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrderStatement
import Definitions.hex_dd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeformMultipleZerosLinearFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option linter.deprecated false
open GlobalTheory GlobalTheory.DeformZeros
variable {k J I : Type} [Field k] [Fintype J] [Fintype I]

theorem GlobalTheory.DeformZeros.iter_eq (f : PowerSeries k) (l : ℕ) :
    (PowerSeries.derivativeFun)^[l] f = (PowerSeries.derivative k)^[l] f := by sorry
