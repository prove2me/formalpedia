-- Prove2me | Theorems.hex_2c.hex_13.Thm_GlobalTheory_RegSS_IdemDet_exists_factor
-- name    : GlobalTheory.RegSS.IdemDet.exists_factor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:04:32.479027+00:00
-- url     : https://prove2.me/theorems/2c137a21-c5b5-4afb-a11b-e493cf11f632
-- title:
--   Idem Det: exists factor
-- statement:
--   The Idem Det construction uses the exists factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetRestrictRangeIdempotentMatrix.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetRestrictRangeIdempotentMatrix.lean#L13-L30

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_23.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetRestrictRangeIdempotentMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RegSS
noncomputable section
open Matrix Formalism.UG
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.IdemDet

theorem GlobalTheory.RegSS.IdemDet.exists_factor {F m : Type} [Field F] [Fintype m] [DecidableEq m] (p : Matrix m m F)
    (h0 : p ≠ 0) (hp : p * p = p) :
    ∃ (d : ℕ) (A : Matrix m (Fin d) F) (B : Matrix (Fin d) m F), 0 < d ∧ A * B = p ∧ B * A = 1 := by sorry
