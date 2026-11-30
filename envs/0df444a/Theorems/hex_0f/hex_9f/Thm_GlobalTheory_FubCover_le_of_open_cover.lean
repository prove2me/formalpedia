-- Prove2me | Theorems.hex_0f.hex_9f.Thm_GlobalTheory_FubCover_le_of_open_cover
-- name    : GlobalTheory.FubCover.le_of_open_cover
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:56:43.40375+00:00
-- url     : https://prove2.me/theorems/0f9f8a14-4b70-4af0-b2db-3f863486a2e0
-- title:
--   Fub Cover: le of open cover
-- statement:
--   The Fub Cover construction uses the le of open cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasureLeOfLocalLe.lean#L7-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasureLeOfLocalLe.lean#L7-L52

import Mathlib
import Definitions.hex_c0.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureLeOfLocalLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory TopologicalSpace
open GlobalTheory GlobalTheory.FubCover

theorem GlobalTheory.FubCover.le_of_open_cover (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (M M' : Measure X) (S : X → Set X) (W : Set X)
    (hS : ∀ x, IsOpen (S x)) (hx : ∀ x ∈ W, x ∈ S x) (hW : M Wᶜ = 0)
    (h : ∀ x ∈ W, ∀ A : Set X, MeasurableSet A → A ⊆ S x → M A ≤ M' A) : M ≤ M' := by sorry
