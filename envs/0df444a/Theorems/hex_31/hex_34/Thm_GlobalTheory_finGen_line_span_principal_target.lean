-- Prove2me | Theorems.hex_31.hex_34.Thm_GlobalTheory_finGen_line_span_principal_target
-- name    : GlobalTheory.finGen_line_span_principal_target
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:45.747973+00:00
-- url     : https://prove2.me/theorems/3134cfa4-4fcc-4985-bc49-408bc4bcc5d1
-- title:
--   Global Theory: fin Gen line span principal target
-- statement:
--   The Global Theory construction uses the fin Gen line span principal target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneLatticeSpanSingleton.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneLatticeSpanSingleton.lean#L42-L43

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_52.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneLatticeSpanSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem GlobalTheory.finGen_line_span_principal_target : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (I : Type) [Finite I] (u : I → V), v.Integers O → Module.finrank C V = 1 → (∃ i, u i ≠ 0) → ∃ w : V, w ≠ 0 ∧ Submodule.span O (Set.range u) = Submodule.span O {w} := by sorry
