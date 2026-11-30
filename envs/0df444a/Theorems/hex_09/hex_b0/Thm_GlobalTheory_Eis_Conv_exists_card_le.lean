-- Prove2me | Theorems.hex_09.hex_b0.Thm_GlobalTheory_Eis_Conv_exists_card_le
-- name    : GlobalTheory.Eis.Conv.exists_card_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:14:18.38247+00:00
-- url     : https://prove2.me/theorems/09b0bd7c-889f-58ee-8b2d-84a44b43ca5d
-- title:
--   Conv: exists card le
-- statement:
--   The Conv construction uses the exists card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L193-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L193-L209

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {E A : Type} [Field E] [CommRing A] [Nontrivial A] (j : E →+* A) {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] [DecidableEq ι] (e : n ⊕ n ≃ ι)
variable [TopologicalSpace A] [IsTopologicalRing A]

theorem GlobalTheory.Eis.Conv.exists_card_le (hF : ∀ Ω : Set A, IsCompact Ω → {x : E | j x ∈ Ω}.Finite) {Q : Type} {Z w : Q → GL ι A}
    (hZ : ∀ q, Z q ∈ (bc j).range) (hi : Function.Injective Z) (hw : Bdd w) :
    ∃ N : ℕ, ∀ (z : GL ι A) (T : Finset Q), (∀ q ∈ T, Z q = z * w q) → T.card ≤ N := by sorry
