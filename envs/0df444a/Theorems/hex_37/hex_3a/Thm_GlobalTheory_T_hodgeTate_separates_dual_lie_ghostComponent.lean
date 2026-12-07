-- Prove2me | Theorems.hex_37.hex_3a.Thm_GlobalTheory_T_hodgeTate_separates_dual_lie_ghostComponent
-- name    : GlobalTheory.T.hodgeTate_separates_dual_lie_ghostComponent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:30:00.464483+00:00
-- url     : https://prove2.me/theorems/373abb64-455c-51bf-bb4c-5e6c110fd421
-- title:
--   T: hodge Tate separates dual lie ghost Component
-- statement:
--   The T construction uses the hodge Tate separates dual lie ghost Component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSeparatesDualLieGhostComponentStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSeparatesDualLieGhostComponentStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSeparatesDualLieGhostComponent
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_10.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSeparatesDualLieGhostComponentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodgeTate_separates_dual_lie_ghostComponent : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ G : PDivGroup p O, HasDatum hε G → (∀ x : G.dual.Lie, (∀ t, x (hodgeTate G t) = 0) → x = 0) ∧ (∀ x : G.dual.Lie, ∃ y : latt G, ∀ t, WittVector.fontaineTheta O p (y.1 t) = x (hodgeTate G t)) := by sorry
