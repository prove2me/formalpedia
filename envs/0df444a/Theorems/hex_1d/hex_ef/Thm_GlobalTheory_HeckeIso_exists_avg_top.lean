-- Prove2me | Theorems.hex_1d.hex_ef.Thm_GlobalTheory_HeckeIso_exists_avg_top
-- name    : GlobalTheory.HeckeIso.exists_avg_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:04.711803+00:00
-- url     : https://prove2.me/theorems/1def2527-2af8-5e49-8365-e1cdd91d8514
-- title:
--   Hecke Iso: exists avg top
-- statement:
--   The Hecke Iso construction uses the exists avg top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L69-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L69-L97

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

theorem GlobalTheory.HeckeIso.exists_avg_top (ρ : G →* Module.End ℂ V) (hfin : ∀ x, (Set.range fun k => ρ k x).Finite) :
    ∃ P : Module.End ℂ V, (∀ x k, ρ k (P x) = P x) ∧ (∀ x, (∀ k, ρ k x = x) → P x = x) ∧
      (∀ x k, P (ρ k x) = P x) ∧
      ∀ x y, ∃ (ι : Type) (_ : Fintype ι) (k : ι → G) (c : ℂ),
        P x = c • ∑ i, ρ (k i) x ∧ P y = c • ∑ i, ρ (k i) y := by sorry
