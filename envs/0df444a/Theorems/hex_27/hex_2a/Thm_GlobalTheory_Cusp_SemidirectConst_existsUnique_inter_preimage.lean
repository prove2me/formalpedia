-- Prove2me | Theorems.hex_27.hex_2a.Thm_GlobalTheory_Cusp_SemidirectConst_existsUnique_inter_preimage
-- name    : GlobalTheory.Cusp.SemidirectConst.existsUnique_inter_preimage
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:11:41.890578+00:00
-- url     : https://prove2.me/theorems/272a21fc-355d-5e80-b7c2-ad059d794d6c
-- title:
--   Semidirect Const: exists Unique inter preimage
-- statement:
--   The Semidirect Const construction uses the exists Unique inter preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMeasureProductGroups.lean#L54-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMeasureProductGroups.lean#L54-L79

import Mathlib
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurePreservingConj
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureProductGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.SemidirectConst

theorem GlobalTheory.Cusp.SemidirectConst.existsUnique_inter_preimage : ∀ (G G₁ : Type) [Group G] [Group G₁] (Γ N N' : Subgroup G) (Γ₁ N₁ : Subgroup G₁) (s : N₁ →* N) (π : N →* N₁),
    (∀ u, π (s u) = u) → (∀ v, π v = 1 ↔ (v : G) ∈ N') →
    (∀ u : N₁, (u : G₁) ∈ Γ₁ → (s u : G) ∈ Γ) → (∀ v : N, (v : G) ∈ Γ → (π v : G₁) ∈ Γ₁) →
    ∀ (A : Set N) (B : Set N₁), (∀ v : N, ∃! δ : (Γ ⊓ N').subgroupOf N, (δ : N) * v ∈ A) →
    (∀ u : N₁, ∃! γ : Γ₁.subgroupOf N₁, (γ : N₁) * u ∈ B) →
    ∀ v : N, ∃! γ : Γ.subgroupOf N, (γ : N) * v ∈ A ∩ π ⁻¹' B := by sorry
