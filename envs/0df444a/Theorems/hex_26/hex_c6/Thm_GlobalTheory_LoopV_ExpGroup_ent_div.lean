-- Prove2me | Theorems.hex_26.hex_c6.Thm_GlobalTheory_LoopV_ExpGroup_ent_div
-- name    : GlobalTheory.LoopV.ExpGroup.ent_div
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:39:49.048131+00:00
-- url     : https://prove2.me/theorems/26c6f2ab-ea63-535e-9919-74fa4f6e3e7e
-- title:
--   Exp Group: ent div
-- statement:
--   The Exp Group construction uses the ent div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExponentialUnipotentStabilizer.lean#L195-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExponentialUnipotentStabilizer.lean#L195-L208

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_e0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.ExpGroup
variable {K : Type} [Field K] {N : ℕ}
variable [NumberField K]

theorem GlobalTheory.LoopV.ExpGroup.ent_div {I : Ideal (𝓞 K)} {c : ℕ} {x : Matrix (Fin N) (Fin N) K}
    (hx : x ∈ ent K N (Ideal.span {(c : 𝓞 K)} * I)) : ∃ x' ∈ ent K N I, x = c • x' := by sorry
