-- Prove2me | solution 1 for GlobalTheory.HeckeIso.IsAvg.pair_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:58:36.244649+00:00
-- url     : https://prove2.me/submissions/089d431b-3c13-4587-8c1d-1c9fab7a300c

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
variable {ρ : G →* Module.End ℂ V} {K : Subgroup G} {P : Module.End ℂ V}
namespace GlobalTheory.HeckeIso
namespace IsAvg
theorem _root_.solution (h : IsAvg ρ K P) (X : Submodule ℂ (V × V))
    (hX : ∀ k ∈ K, ∀ z ∈ X, (ρ k z.1, ρ k z.2) ∈ X) {z : V × V} (hz : z ∈ X) : (P z.1, P z.2) ∈ X := by
  obtain ⟨ι, _, k, c, hk, e1, e2⟩ := h.pair z.1 z.2
  have : (P z.1, P z.2) = c • ∑ i, (ρ (k i) z.1, ρ (k i) z.2) := by
    rw [e1, e2]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [this]
  exact X.smul_mem _ (X.sum_mem fun i _ => hX _ (hk i) z hz)
end IsAvg
end GlobalTheory.HeckeIso
