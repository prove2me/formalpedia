-- Prove2me | Theorems.hex_44.hex_5b.Thm_GlobalTheory_CompactOpenIntegers_exists_compact_of_span
-- name    : GlobalTheory.CompactOpenIntegers.exists_compact_of_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:23:50.75984+00:00
-- url     : https://prove2.me/theorems/445bdf42-4d90-561e-b951-9d7e913de3ce
-- title:
--   Compact Open Integers: exists compact of span
-- statement:
--   The Compact Open Integers construction uses the exists compact of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L224-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L224-L235

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
variable {S : Type} [CommRing S] {n : Type} [Fintype n] [DecidableEq n]
variable [TopologicalSpace S] [IsTopologicalRing S] {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.CompactOpenIntegers.exists_compact_of_span {Λ : Set (n → S)} (hΛ : IsCompact Λ) {y : n → S} (hy : y ∈ Submodule.span S Λ) :
    ∃ C : Set (n → S), IsCompact C ∧ ∀ M : Matrix n n S, (∀ z ∈ Λ, M *ᵥ z ∈ Λ) → M *ᵥ y ∈ C := by sorry
