-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_analyticOnNhd_fe215d648f2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:42:22.786875+00:00
-- url     : https://prove2.me/submissions/e1abd89b-3026-4809-a620-c1a95e6cc501

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology
noncomputable section
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]
namespace GroundTheory.Heights₂.Heights.EffectiveHS
namespace HolomorphicAlong
theorem _root_.solution {z : MS → (Fin n → ℂ)} {u : MS → ℂ}
    (hu : HolomorphicAlong z u) (e : OpenPartialHomeomorph MS (Fin n → ℂ))
    (hz : ∀ q ∈ e.source, z q = e q) : AnalyticOnNhd ℂ (u ∘ e.symm) e.target := by
  intro x hx
  have hq : e.symm x ∈ e.source := e.map_target hx
  obtain ⟨e', hq', hz', han⟩ := hu (e.symm x)
  have hex : e' (e.symm x) = x := by rw [← hz' _ hq', hz _ hq, e.right_inv hx]
  have hx' : x ∈ e'.target := hex ▸ e'.map_source hq'
  refine (han x hx').congr ?_
  have h1 : ∀ᶠ x' in 𝓝 x, x' ∈ e.target := e.open_target.mem_nhds hx
  have h2 : ∀ᶠ x' in 𝓝 x, e.symm x' ∈ e'.source :=
    (e.continuousAt_symm hx).preimage_mem_nhds (e'.open_source.mem_nhds hq')
  filter_upwards [h1, h2] with x' h1 h2
  have h3 : e' (e.symm x') = x' := by rw [← hz' _ h2, hz _ (e.map_target h1), e.right_inv h1]
  have h4 : e'.symm x' = e.symm x' := by
    calc e'.symm x' = e'.symm (e' (e.symm x')) := by rw [h3]
      _ = e.symm x' := e'.left_inv h2
  simp only [Function.comp_apply, h4]
end HolomorphicAlong
end GroundTheory.Heights₂.Heights.EffectiveHS
