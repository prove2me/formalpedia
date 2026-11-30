-- Prove2me | Theorems.hex_08.hex_b1.Thm_GlobalTheory_IwConst_Adapted_trace_cmb_mul_cmb_star
-- name    : GlobalTheory.IwConst.Adapted.trace_cmb_mul_cmb_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:33:01.898308+00:00
-- url     : https://prove2.me/theorems/08b144b0-798f-5768-9296-5c5b5cb70ac4
-- title:
--   Adapted: trace cmb mul cmb star
-- statement:
--   The Adapted construction uses the trace cmb mul cmb star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceCmbMulCmbStar.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceCmbMulCmbStar.lean#L15-L17

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_cc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceCmbMulCmbStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.Adapted
variable {n a b c e : ℕ}

theorem GlobalTheory.IwConst.Adapted.trace_cmb_mul_cmb_star {E : Fin a → Matrix (Fin n) (Fin n) ℂ} {F : Fin b → Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i k, (E i * (F k)ᴴ).trace = 0) (x : Fin a → ℝ) (y : Fin b → ℝ) : (cmb E x * (cmb F y)ᴴ).trace = 0 := by sorry
