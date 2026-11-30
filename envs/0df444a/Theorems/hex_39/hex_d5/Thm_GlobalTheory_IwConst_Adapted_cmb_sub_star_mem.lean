-- Prove2me | Theorems.hex_39.hex_d5.Thm_GlobalTheory_IwConst_Adapted_cmb_sub_star_mem
-- name    : GlobalTheory.IwConst.Adapted.cmb_sub_star_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:33:02.622815+00:00
-- url     : https://prove2.me/theorems/39d51410-229a-5b8d-aa8a-13045e3ef456
-- title:
--   Adapted: cmb sub star mem
-- statement:
--   The Adapted construction uses the cmb sub star mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceCmbMulCmbStar.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceCmbMulCmbStar.lean#L57-L61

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

theorem GlobalTheory.IwConst.Adapted.cmb_sub_star_mem {E : Fin a → Matrix (Fin n) (Fin n) ℂ} {S : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (h : ∀ i, E i - (E i)ᴴ ∈ S) (x : Fin a → ℝ) : cmb E x - (cmb E x)ᴴ ∈ S := by sorry
