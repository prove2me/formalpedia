-- Prove2me | Theorems.hex_05.hex_62.Thm_GlobalTheory_Honda_OneTerm_norm_pow_apply
-- name    : GlobalTheory.Honda.OneTerm.norm_pow_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:56:55.700929+00:00
-- url     : https://prove2.me/theorems/05624455-3c47-5e1c-bdcc-470ede5671cd
-- title:
--   One Term: norm pow apply
-- statement:
--   The One Term construction uses the norm pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaTypeReductionToOneTerm.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaTypeReductionToOneTerm.lean#L20-L23

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormSubLeMaxOfUltrametricField
import Definitions.hex_0c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaTypeReductionToOneTerm
import Theorems.hex_ea.hex_86.Thm_GlobalTheory_Honda_TwistedDivision_norm_pow_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.OneTerm
variable {K : Type} [NormedField K]

theorem GlobalTheory.Honda.OneTerm.norm_pow_apply (τ : K →+* K) (hτ : ∀ x, ‖τ x‖ = ‖x‖) (i : ℕ) (x : K) : ‖(τ ^ i) x‖ = ‖x‖ := by sorry
