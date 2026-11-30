-- Prove2me | Theorems.hex_22.hex_f2.Thm_GlobalTheory_IwConst_FlagTrace_mul_mem_lowers
-- name    : GlobalTheory.IwConst.FlagTrace.mul_mem_lowers
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:03:26.241236+00:00
-- url     : https://prove2.me/theorems/22f2485f-a216-5993-9d90-df627d778062
-- title:
--   Flag Trace: mul mem lowers
-- statement:
--   The Flag Trace construction uses the mul mem lowers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceLoweringMulKeepingIsotropicFlag.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceLoweringMulKeepingIsotropicFlag.lean#L22-L28

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_df.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceLoweringMulKeepingIsotropicFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.FlagTrace
variable {n a : ℕ} {ε : Fin n → Bool} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}

theorem GlobalTheory.IwConst.FlagTrace.mul_mem_lowers {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lowers ε W) (hY : Y ∈ keeps ε W) :
    X * Y ∈ lowers ε W := by sorry
