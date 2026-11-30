-- Prove2me | Theorems.hex_48.hex_02.Thm_GlobalTheory_DualFrameSpan_pairing_nondegenerate
-- name    : GlobalTheory.DualFrameSpan.pairing_nondegenerate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T12:51:40.36866+00:00
-- url     : https://prove2.me/theorems/48025684-dfaf-44d1-ad17-4d9b4c5a5255
-- title:
--   Dual Frame Span: pairing nondegenerate
-- statement:
--   The Dual Frame Span construction uses the pairing nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDualFrameSpanUnitaryRepresentation.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDualFrameSpanUnitaryRepresentation.lean#L42-L51

import Mathlib
import Definitions.hex_63.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDualFrameSpanUnitaryRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.DualFrameSpan
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem GlobalTheory.DualFrameSpan.pairing_nondegenerate (W : Submodule ℂ (H →ₗ[ℂ] H))
    (hW : ∀ X ∈ W, LinearMap.adjoint X ∈ W) : (pairing W).Nondegenerate := by sorry
