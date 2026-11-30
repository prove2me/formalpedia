-- Prove2me | Theorems.hex_18.hex_92.Thm_GlobalTheory_PD_Model_tw_eq_span
-- name    : GlobalTheory.PD.Model.tw_eq_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:13.300198+00:00
-- url     : https://prove2.me/theorems/1892e71a-54a0-51fa-82ea-859682dcdaa1
-- title:
--   Model: tw eq span
-- statement:
--   The Model construction uses the tw eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L91-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L91-L105

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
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
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
variable (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} (x : Fin (d + 1) → F)

theorem GlobalTheory.PD.Model.tw_eq_span (hx : ∀ i, x i ≠ 0) (m : ℤ) {I : Finset (Fin (d + 1))} {i : Fin (d + 1)} (hi : i ∈ I) :
    tw k x m I = (Submodule.span (rA k x I) {(x i / x 0) ^ m}).restrictScalars k := by sorry
