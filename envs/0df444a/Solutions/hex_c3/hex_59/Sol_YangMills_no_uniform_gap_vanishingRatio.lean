-- Prove2me | solution 1 for YangMills.no_uniform_gap_vanishingRatio
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:05:19.181166+00:00
-- url     : https://prove2.me/submissions/3b23d084-9c3e-4a24-b85b-cbfd0a5c169c

import Definitions.hex_96.hex_06.Def_YangMillsScaling_Defs
open Filter Topology
open YangMills


namespace YangMills

lemma not_uniform_of_tendsto_zero {r a : ℕ → ℝ}
    (h : Tendsto (fun n => physicalRate (r n) (a n)) atTop (𝓝 0)) :
    ¬ ∃ Δ, HasUniformPhysicalGap r a Δ := by
  rintro ⟨Δ, hΔ, hle⟩
  have hone : Tendsto (fun _ : ℕ => Δ) atTop (𝓝 Δ) := tendsto_const_nhds
  have hzero : Δ ≤ 0 := le_of_tendsto_of_tendsto hone h (Eventually.of_forall hle)
  linarith

end YangMills

theorem solution :
    ¬ ∃ Δ, HasUniformPhysicalGap vanishingRatio (fun _ => 1) Δ := by
  apply not_uniform_of_tendsto_zero
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add (tendsto_natCast_atTop_atTop (R := ℝ)) tendsto_const_nhds
  simpa [Function.comp_def, one_div, physicalRate_vanishingRatio] using
    tendsto_inv_atTop_zero.comp hnat
