-- Prove2me | Theorems.hex_16.hex_d9.Thm_GlobalTheory_HeckeIso_ann_transfer
-- name    : GlobalTheory.HeckeIso.ann_transfer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:00:29.389213+00:00
-- url     : https://prove2.me/theorems/16d9de40-a3ee-5212-9de9-b30294ba9e00
-- title:
--   Hecke Iso: ann transfer
-- statement:
--   The Hecke Iso construction uses the ann transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L309-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L309-L344

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : G →* Module.End ℂ V}
variable {ι : Type} (ρ : G →* Module.End ℂ V) (Gv Gc : ι → Subgroup G) (J : Subgroup G)
variable {ρ Gv Gc J}

theorem GlobalTheory.HeckeIso.ann_transfer {A B : Subgroup G} (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hd : ∀ g, ∃ x ∈ A, ∃ y ∈ B, g = x * y)
    (hJ : ∀ k ∈ J, ∃ x ∈ A ⊓ J, ∃ y ∈ B ⊓ J, k = x * y) {P Q : Module.End ℂ V} (hP : IsAvg ρ (A ⊓ J) P)
    (hQ : IsAvg ρ (B ⊓ J) Q) {S₁ S₂ : Submodule ℂ V} (h₁ : Irr ρ S₁) (h₂ : Irr ρ S₂) (n₁ : fixIn ρ J S₁ ≠ ⊥)
    {X : Submodule ℂ (V × V)} (hX : IsGraph ρ A S₁ S₂ X) {c : Module.End ℂ V} (hcm : c ∈ locAlg ρ A B)
    (h0 : ∀ x ∈ fixIn ρ J S₁, c x = 0) : ∀ x ∈ fixIn ρ J S₂, c x = 0 := by sorry
