-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.initialBandFromRightReserveLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:47:52.744743+00:00
-- url     : https://prove2.me/submissions/778c8ec6-7a95-4ae6-9b59-54258b94c291

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (U : ℝ → ℝ) (u R : ℝ) (h0 : U 0 ∈ Icc (-R) R)
    (hu : u ∈ Ioo (-R) R) (hU : Tendsto U (𝓝[>] (0:ℝ)) (𝓝 u)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 s, U r ∈ Icc (-R) R := by
  obtain ⟨δ,hδ,H⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp
    (hU (Ioo_mem_nhds hu.1 hu.2))
  filter_upwards [(nhdsGT_basis (0:ℝ)).mem_iff.mpr ⟨δ,hδ,subset_rfl⟩] with s hs r hr
  rcases hr.1.eq_or_lt with he | hp
  · rwa [← he]
  · exact Ioo_subset_Icc_self (H ⟨hp,hr.2.trans_lt hs.2⟩)
