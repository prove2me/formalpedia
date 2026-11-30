-- Prove2me | Theorems.hex_04.hex_47.Thm_GlobalTheory_PrimLift_Etale_val_mk
-- name    : GlobalTheory.PrimLift.Etale.val_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:31:35.914731+00:00
-- url     : https://prove2.me/theorems/0447be9f-5b8f-4812-b1a0-f2b30b81ed23
-- title:
--   Etale: val mk
-- statement:
--   The Etale construction uses the val mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenGraph.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenGraph.lean#L22-L23

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimLift
variable {X : Type} [TopologicalSpace X]

theorem GlobalTheory.PrimLift.Etale.val_mk (P : Set X → (X → ℂ) → Prop) (y : X) (c : ℂ) :
    (Etale.mk P y c).val = c := by sorry

attribute [defeq] GlobalTheory.PrimLift.Etale.val_mk
