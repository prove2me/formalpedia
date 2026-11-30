-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.HP.continuousOn_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:56:38.673845+00:00
-- url     : https://prove2.me/submissions/b6e2a98f-2a17-4374-bff6-5e0e4b5d5176

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Theorems.hex_9f.hex_f7.Thm_PositivityTheory_Rg_Sw_AbsSt_HP_eventually_unif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.HP
variable {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Rg.Sw.AbsSt.HP
theorem _root_.solution {C : Set X} {U : Set ℂ} {F : X → ℂ → ℂ} (hU : IsOpen U)
    (hF : ContinuousOn (fun y : X × ℂ => F y.1 y.2) (C ×ˢ U)) (hd : ∀ x ∈ C, DifferentiableOn ℂ (F x) U) :
    ContinuousOn (fun y : X × ℂ => deriv (F y.1) y.2) (C ×ˢ U) := by
  intro ⟨x₀, z₀⟩ ⟨hx₀, hz₀⟩
  have hT : TendstoLocallyUniformlyOn F (F x₀) (𝓝[C] x₀) U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K hKU hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [nhdsWithin_le_nhds (eventually_unif hF hK hKU hx₀ hε), self_mem_nhdsWithin]
      with x hx hxC ζ hζ
    rw [dist_comm, dist_eq_norm]
    exact hx ζ hζ hxC (hKU hζ)
  have hD : ∀ᶠ x in 𝓝[C] x₀, DifferentiableOn ℂ (F x) U := by
    filter_upwards [self_mem_nhdsWithin] with x hx using hd x hx
  have hT' := hT.deriv hD hU
  have hc : ContinuousAt (deriv (F x₀)) z₀ :=
    (((hd x₀ hx₀).deriv hU).continuousOn z₀ hz₀).continuousAt (hU.mem_nhds hz₀)
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨t, ht, hA⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp hT') (ε / 2) (half_pos hε) z₀ hz₀
  have hB := (Metric.continuousAt_iff'.mp hc) (ε / 2) (half_pos hε)
  have hB' : ∀ᶠ y in 𝓝[U] z₀, y ∈ t ∧ dist (deriv (F x₀) y) (deriv (F x₀) z₀) < ε / 2 :=
    Filter.inter_mem ht (nhdsWithin_le_nhds hB)
  rw [nhdsWithin_prod_eq]
  filter_upwards [Filter.prod_mem_prod hA hB'] with q hq
  have h1 : dist (deriv (F x₀) q.2) (deriv (F q.1) q.2) < ε / 2 := hq.1 q.2 hq.2.1
  have h2 : dist (deriv (F x₀) q.2) (deriv (F x₀) z₀) < ε / 2 := hq.2.2
  show dist (deriv (F q.1) q.2) (deriv (F x₀) z₀) < ε
  have h3 := dist_triangle (deriv (F q.1) q.2) (deriv (F x₀) q.2) (deriv (F x₀) z₀)
  rw [dist_comm] at h1
  linarith
end PositivityTheory.Rg.Sw.AbsSt.HP
