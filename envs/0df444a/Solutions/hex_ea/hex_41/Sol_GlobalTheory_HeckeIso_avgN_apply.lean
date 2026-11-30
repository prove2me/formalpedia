-- Prove2me | solution 1 for GlobalTheory.HeckeIso.avgN_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:49:07.944639+00:00
-- url     : https://prove2.me/submissions/3900ba6d-da6d-45d3-b3d6-b6dba5d8cb0b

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
namespace GlobalTheory.HeckeIso
theorem _root_.solution (ρ : G →* Module.End ℂ V) (N : Subgroup G) [Fintype (G ⧸ N)] (x : V) :
    avgN ρ N x = ((Fintype.card (G ⧸ N) : ℂ)⁻¹) • ∑ q : G ⧸ N, ρ q.out x := by
  simp only [avgN, LinearMap.smul_apply, LinearMap.sum_apply]
end GlobalTheory.HeckeIso
