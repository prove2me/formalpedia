-- Prove2me | Theorems.hex_02.hex_5d.Thm_GlobalTheory_HeckeIso_exists_normal
-- name    : GlobalTheory.HeckeIso.exists_normal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:30.387495+00:00
-- url     : https://prove2.me/theorems/025d5687-9f1e-42fb-8387-e03465b5845f
-- title:
--   Hecke Iso: exists normal
-- statement:
--   The Hecke Iso construction uses the exists normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L59-L67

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

theorem GlobalTheory.HeckeIso.exists_normal (ρ : G →* Module.End ℂ V) (x : V) (hfin : (Set.range fun k => ρ k x).Finite) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ s ∈ N, ρ s x = x := by sorry
