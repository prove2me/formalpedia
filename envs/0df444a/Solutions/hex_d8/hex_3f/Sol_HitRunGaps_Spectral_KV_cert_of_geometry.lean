-- Prove2me | solution 1 for HitRunGaps.Spectral.KV.cert_of_geometry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:15.534728+00:00
-- url     : https://prove2.me/submissions/fca7418d-7823-4281-a5d8-a1e0a9fd1831

import Theorems.hex_9e.hex_29.Thm_HitRunGaps_Spectral_KV_projection_cert
import Theorems.hex_00.hex_d8.Thm_HitRunGaps_Spectral_KV_residual_bound

open MeasureTheory
noncomputable section

open HitRunGaps.Spectral HitRunGaps.Spectral.KV in
theorem solution {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {c : Space n} {r D P : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P) :
    CertBound K (1 + 4 * (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) / r ^ 2) 1 := by
  intro f hf
  obtain ⟨U, hU, h1, h2, h3, h4⟩ := projection_cert hopen hbdd f hf
  have hM0 : 0 ≤ 4 * (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) / r ^ 2 := by positivity
  have hG : ∀ i j, skew U i j = - skew U j i := by
    intro i j; simp [skew]
  have hres := residual_bound hn hopen hbdd hconv hr hball hD hP0 hP (f - tr U) h3 (skew U) hG h4
  set M := 4 * (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) / r ^ 2 with hM
  set a := antiEnergy (skew U) with ha
  set t := tr U with ht
  have ha0 : 0 ≤ a := by
    rw [ha, antiEnergy]
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _
    split_ifs <;> positivity
  have hht : inner ℝ (f - t) t = a := by
    rw [inner_sub_left, h1, real_inner_self_eq_norm_sq]; linarith
  have hcs : a ≤ ‖f - t‖ * ‖t‖ := by
    rw [← hht]; exact real_inner_le_norm _ _
  have haM : a ≤ M * ‖t‖ ^ 2 := by
    have hsq : a ^ 2 ≤ ‖f - t‖ ^ 2 * ‖t‖ ^ 2 := by
      have := mul_le_mul hcs hcs ha0 (by positivity)
      nlinarith
    have h' : a ^ 2 ≤ M * a * ‖t‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hres (by positivity : (0:ℝ) ≤ ‖t‖ ^ 2)
      nlinarith
    rcases eq_or_lt_of_le ha0 with h0 | h0
    · rw [← h0]; positivity
    · have : a * a ≤ (M * ‖t‖ ^ 2) * a := by nlinarith
      exact le_of_mul_le_mul_right this h0
  have hf' : ‖f‖ ^ 2 = ‖f - t‖ ^ 2 + 2 * a + ‖t‖ ^ 2 := by
    have := norm_add_sq_real (f - t) t
    rw [sub_add_cancel] at this
    rw [this, hht]
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · rw [h1]
    have : frob U = a + ‖t‖ ^ 2 := by linarith
    rw [hf', this]
    nlinarith
  · rw [h1]; linarith
  · linarith
