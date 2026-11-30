-- Prove2me | Theorems.hex_18.hex_1a.Thm_GlobalTheory_PadicComplexHost_mem_iff_norm
-- name    : GlobalTheory.PadicComplexHost.mem_iff_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T16:41:23.508923+00:00
-- url     : https://prove2.me/theorems/181a6786-a204-5048-b9e5-b61db1f32c6c
-- title:
--   Padic Complex Host: mem iff norm
-- statement:
--   The Padic Complex Host construction uses the mem iff norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ValuationCoeEqNorm.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ValuationCoeEqNorm.lean#L21-L24

import Mathlib
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal
open GlobalTheory GlobalTheory.PadicComplexHost
variable (p : ℕ) [hp : Fact p.Prime]

theorem GlobalTheory.PadicComplexHost.mem_iff_norm (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by sorry
