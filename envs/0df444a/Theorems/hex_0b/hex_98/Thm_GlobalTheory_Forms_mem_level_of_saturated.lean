-- Prove2me | Theorems.hex_0b.hex_98.Thm_GlobalTheory_Forms_mem_level_of_saturated
-- name    : GlobalTheory.Forms.mem_level_of_saturated
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:44:05.919045+00:00
-- url     : https://prove2.me/theorems/0b980722-e376-5099-9782-56275f16ba29
-- title:
--   Forms: mem level of saturated
-- statement:
--   The Forms construction uses the mem level of saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L763-L771
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L763-L771

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {Y Y' : Type*} [AddCommGroup Y] [AddCommGroup Y']

theorem GlobalTheory.Forms.mem_level_of_saturated {M : ℤ} {L : Submodule ℤ (Bil Y ℤ)}
    (hL : IsSaturatedSubmodule L) {b : Bil Y ℤ} :
    b ∈ level M L ↔ b ∈ L ∧ ∀ y y', M ∣ b y y' := by sorry
