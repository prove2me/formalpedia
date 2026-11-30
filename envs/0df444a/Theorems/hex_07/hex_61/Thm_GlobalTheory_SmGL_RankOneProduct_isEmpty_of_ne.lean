-- Prove2me | Theorems.hex_07.hex_61.Thm_GlobalTheory_SmGL_RankOneProduct_isEmpty_of_ne
-- name    : GlobalTheory.SmGL.RankOneProduct.isEmpty_of_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:23:11.38188+00:00
-- url     : https://prove2.me/theorems/0761a9ef-1551-55b8-8475-0dc5e8eaaa26
-- title:
--   Rank One Product: is Empty of ne
-- statement:
--   The Rank One Product construction uses the is Empty of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicInductionDetCharactersRankOneEquiv.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicInductionDetCharactersRankOneEquiv.lean#L15-L16

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_6a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicInductionDetCharactersRankOneEquiv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.RankOneProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α : Type} [Fintype α] [LinearOrder α] {c : α → Type} [∀ i, Fintype (c i)] [∀ i, DecidableEq (c i)]
omit [Fintype α] [LinearOrder α] [∀ i, Fintype (c i)] [∀ i, DecidableEq (c i)]

theorem GlobalTheory.SmGL.RankOneProduct.isEmpty_of_ne (g : (Σ i, c i) ≃ Unit) {a : α} (ha : a ≠ (g.symm ()).1) : IsEmpty (c a) := by sorry
