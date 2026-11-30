-- Prove2me | Theorems.hex_2d.hex_b0.Thm_GlobalTheory_PrimLift_Etale_isOpen_graph
-- name    : GlobalTheory.PrimLift.Etale.isOpen_graph
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:32:39.612799+00:00
-- url     : https://prove2.me/theorems/2db05979-dd2c-4fe1-b156-dcf5c661a931
-- title:
--   Etale: is Open graph
-- statement:
--   The Etale construction uses the is Open graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenGraph.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenGraph.lean#L28-L30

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

theorem GlobalTheory.PrimLift.Etale.isOpen_graph {P : Set X → (X → ℂ) → Prop} {O : Set X} {f : X → ℂ} (h : P O f) :
    IsOpen ((fun y => Etale.mk P y (f y)) '' O) := by sorry
