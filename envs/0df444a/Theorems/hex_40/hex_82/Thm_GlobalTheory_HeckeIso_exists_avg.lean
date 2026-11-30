-- Prove2me | Theorems.hex_40.hex_82.Thm_GlobalTheory_HeckeIso_exists_avg
-- name    : GlobalTheory.HeckeIso.exists_avg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:48:07.863796+00:00
-- url     : https://prove2.me/theorems/4082d10d-0610-43fa-8cd1-08b3743a6c7e
-- title:
--   Hecke Iso: exists avg
-- statement:
--   The Hecke Iso construction uses the exists avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L106-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L106-L114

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

theorem GlobalTheory.HeckeIso.exists_avg (ρ : G →* Module.End ℂ V) (K : Subgroup G)
    (hfin : ∀ x, ((fun k => ρ k x) '' (K : Set G)).Finite) : ∃ P, IsAvg ρ K P := by sorry
