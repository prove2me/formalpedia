-- Prove2me | Theorems.hex_19.hex_df.Thm_GlobalTheory_AxLemma_ax_step
-- name    : GlobalTheory.AxLemma.ax_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:33:50.658097+00:00
-- url     : https://prove2.me/theorems/19dfa5b8-4d64-5726-a82f-31269beaba6a
-- title:
--   Ax Lemma: ax step
-- statement:
--   The Ax Lemma construction uses the ax step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedOrbitHasNearbyFixedPoint.lean#L100-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedOrbitHasNearbyFixedPoint.lean#L100-L209

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_5f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootNormSubPowLe
import Definitions.hex_a9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedOrbitHasNearbyFixedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open Polynomial
open GlobalTheory GlobalTheory.AxLemma
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.AxLemma.ax_step (H : Subgroup (GQ l)) (k : ℕ) : ∀ (x : Om l) (r : ℝ) (S : Finset (Om l)),
    (∀ g ∈ H, g x ∈ S) → S.card ≤ 2 ^ k → (∀ g ∈ H, ‖g x - x‖ ≤ r) →
    ∃ y : Om l, (∀ g ∈ H, g y = y) ∧ ‖x - y‖ ≤ cst k * r := by sorry
