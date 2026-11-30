-- Prove2me | solution 1 for Annulus.isDenseDisk_cluster
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:43.064705+00:00
-- url     : https://prove2.me/submissions/9fe66135-4c3a-41cf-82fa-27acfa363b29

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Theorems.hex_73.hex_4e.Thm_Annulus_lintegral_countF_restrict
public import Theorems.hex_e2.hex_4a.Thm_Annulus_volume_ball_le_sq
public import Theorems.hex_95.hex_ae.Thm_Annulus_volume_band_inter_ball

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw0 : 0 < w)
    {z : Plane} {s : ℝ} (hs : 2 * w ≤ s) (T : Finset ι) (ν : ι → Plane)
    (hν : ∀ i ∈ T, ‖ν i‖ = 1) (o : ι → ℝ)
    (hband : ∀ i ∈ T, ∀ x : Plane, o i ≤ inner ℝ x (ν i) → inner ℝ x (ν i) ≤ o i + w / 2 →
      x ∈ (P i).carrier)
    (hzo : ∀ i ∈ T, |inner ℝ z (ν i) - o i| ≤ s) (hT : 12 * s / w ≤ T.card)
    (hD : ball z (2 * s) ⊆ unitDisk) : IsDenseDisk P kDelta z (2 * s) := by
  have hs0 : 0 < s := by linarith
  refine ⟨by positivity, hD, ?_⟩
  set B := ball z (2 * s)
  have hmass : ENNReal.ofReal (18 * s ^ 2) ≤ ∫⁻ x in B, (countF P x : ℝ≥0∞) := by
    rw [lintegral_countF_restrict]
    calc ENNReal.ofReal (18 * s ^ 2) ≤ ∑ _i ∈ T, ENNReal.ofReal (3 / 2 * w * s) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ hw0] at hT
          nlinarith
      _ ≤ ∑ i ∈ T, volume ((P i).carrier ∩ B) :=
          Finset.sum_le_sum fun i hi => volume_band_inter_ball hw0 hs (hν i hi) (hband i hi)
            (hzo i hi)
      _ ≤ ∑ i, volume ((P i).carrier ∩ B) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => zero_le
  have hB : volume B ≤ ENNReal.ofReal (16 * s ^ 2) :=
    (volume_ball_le_sq z (2 * s)).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have hBt : volume B ≠ ∞ := measure_ball_lt_top.ne
  have hsub : ∫⁻ x in B, (countF P x : ℝ≥0∞) ≤
      (∫⁻ x in B, ((countF P x : ℝ≥0∞) - 1)) + volume B := by
    calc ∫⁻ x in B, (countF P x : ℝ≥0∞) ≤ ∫⁻ x in B, (((countF P x : ℝ≥0∞) - 1) + 1) :=
          lintegral_mono fun x => le_tsub_add
      _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const, one_mul]
  have hδ : ENNReal.ofReal kDelta * volume B + volume B < ENNReal.ofReal (18 * s ^ 2) := by
    calc ENNReal.ofReal kDelta * volume B + volume B
        ≤ ENNReal.ofReal kDelta * ENNReal.ofReal (16 * s ^ 2) + ENNReal.ofReal (16 * s ^ 2) := by
          gcongr
      _ = ENNReal.ofReal ((1 + kDelta) * (16 * s ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by norm_num [kDelta]),
            ← ENNReal.ofReal_add (by norm_num [kDelta]; positivity) (by positivity)]
          ring_nf
      _ < ENNReal.ofReal (18 * s ^ 2) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          norm_num [kDelta]; nlinarith
  have := lt_of_lt_of_le hδ (hmass.trans hsub)
  exact (ENNReal.add_lt_add_iff_right hBt).1 this
end Annulus
