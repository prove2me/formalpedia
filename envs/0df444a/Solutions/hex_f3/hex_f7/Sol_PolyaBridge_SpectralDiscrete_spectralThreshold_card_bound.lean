-- Prove2me | solution 1 for PolyaBridge.SpectralDiscrete.spectralThreshold_card_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:30.035128+00:00
-- url     : https://prove2.me/submissions/c77288de-610c-446b-a4a5-fdd27fa7fadb

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_1f.hex_5d.Thm_PolyaBridge_SpectralDiscrete_orthonormal_card_bound_of_compact

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralDiscrete
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.SpectralDiscrete
theorem _root_.solution {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T) {s : ℝ} (hs : 0 < s) :
    ∃ N : ℕ, ∀ j : ℕ, s ∈ CompactSpectral.SpectralThreshold T j → j ≤ N := by
  classical
  obtain ⟨K, hK, hTK⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := T.toLinearMap) hCompact (1 / s)
  obtain ⟨N, hN⟩ := orthonormal_card_bound_of_compact hK
  refine ⟨N, ?_⟩
  intro j hj
  obtain ⟨_, e, he, ν, hν⟩ := hj
  apply hN he
  intro i
  have hνPos : 0 < ν i := hs.trans_le (hν i).2
  apply hTK
  refine ⟨(1 / ν i) • e i, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hνPos), he.norm_eq_one i, mul_one]
    exact one_div_le_one_div_of_le hs (hν i).2
  · rw [map_smul]
    change (1 / ν i) • T (e i) = e i
    rw [(hν i).1, smul_smul, one_div,
      inv_mul_cancel₀ hνPos.ne', one_smul]
end PolyaBridge.SpectralDiscrete
