-- Prove2me | Theorems.hex_41.hex_99.Thm_GlobalTheory_HeckeIso_locAlg_comm
-- name    : GlobalTheory.HeckeIso.locAlg_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:59:15.64616+00:00
-- url     : https://prove2.me/theorems/41991f5c-6ae1-4616-bf12-060b09bad9b3
-- title:
--   Hecke Iso: loc Alg comm
-- statement:
--   The Hecke Iso construction uses the loc Alg comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L285-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L285-L291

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

theorem GlobalTheory.HeckeIso.locAlg_comm {A B A' B' : Subgroup G} (hle : A' ≤ B) {d d' : Module.End ℂ V} (hd : d ∈ locAlg ρ A B)
    (hd' : d' ∈ locAlg ρ A' B') (x : V) : d (d' x) = d' (d x) := by sorry
