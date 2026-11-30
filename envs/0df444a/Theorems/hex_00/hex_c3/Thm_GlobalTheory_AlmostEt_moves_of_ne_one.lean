-- Prove2me | Theorems.hex_00.hex_c3.Thm_GlobalTheory_AlmostEt_moves_of_ne_one
-- name    : GlobalTheory.AlmostEt.moves_of_ne_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:18:59.372822+00:00
-- url     : https://prove2.me/theorems/00c328f6-ee8d-5dd2-ac18-2bb5a7ad5777
-- title:
--   Almost Et: moves of ne one
-- statement:
--   The Almost Et construction uses the moves of ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlmostPurityMovesIntegersOfNeOne.lean#L15-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlmostPurityMovesIntegersOfNeOne.lean#L15-L47

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_3d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MovesIntegersAlmostUnitDistanceFixedSubfieldStatement
import Definitions.hex_a6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerAutomorphismMovesIntegersAlmostUnitStatement
import Definitions.hex_eb.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLagrangeResolventOfPGroupFaithfulStatement
import Definitions.hex_f1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedFieldAlmostEtaleOfMovesIntegersStatement
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalSubgroupNotMovesUniformBoundStatement
import Definitions.hex_20.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MovesIntegersAlmostUnitOfCoprimeOrderStatement
import Definitions.hex_45.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxPthRootFixedSubfieldOfAlmostEtaleStatement
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostPurityMovesIntegersOfNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.moves_of_ne_one : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → 0 < v (p : L) → v (p : L) < 1 → ∀ (G : Type) [Group G] [MulSemiringAction G L] [Finite G] [FaithfulSMul G L], (∀ (g : G) (x : L), v (g • x) = v x) → ∀ ζ : L, IsPrimitiveRoot ζ p → (∀ g : G, g • ζ = ζ) → ApproxRoot p v (Fix L (⊤ : Subgroup G)) → ∀ σ : G, σ ≠ 1 → Moves v ⊤ σ := by sorry
