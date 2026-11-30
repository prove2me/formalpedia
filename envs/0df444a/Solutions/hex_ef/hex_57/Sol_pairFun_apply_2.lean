-- Prove2me | solution 2 for pairFun_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:27:40.461991+00:00
-- url     : https://prove2.me/submissions/3de215b8-903f-43b3-96ea-790ee5803696

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution {n : ℕ} (u v : Fin n → L2N) (ω : Fin n → ℂ) (T : L2N →L[ℂ] L2N) :
    pairFun u v ω T = ∑ i, ω i * ⟪u i, T (v i)⟫_ℂ := by
  simp [pairFun, ContinuousLinearMap.sum_apply]
