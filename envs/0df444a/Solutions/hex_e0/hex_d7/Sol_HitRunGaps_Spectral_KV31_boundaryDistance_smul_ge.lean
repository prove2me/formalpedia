-- Prove2me | solution 1 for HitRunGaps.Spectral.KV31.boundaryDistance_smul_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:07.64469+00:00
-- url     : https://prove2.me/submissions/572fd26d-b522-4472-9c4e-1fbce828c95f

import Definitions.hex_22.hex_72.Def_HitRunGaps_Spectral_Constants

open MeasureTheory
noncomputable section
open HitRunGaps.Spectral

theorem solution {n : ℕ} (hn : 0 < n) {K : Set (Space n)} (hK : Convex ℝ K)
    (hbdd : Bornology.IsBounded K) {r : ℝ}
    (hB : Metric.ball 0 r ⊆ K) {y : Space n} (hy : y ∈ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    r * (1 - t) ≤ boundaryDistance K (t • y) := by
  unfold boundaryDistance
  have hsub : Metric.ball (t • y) (r * (1 - t)) ⊆ K := by
    intro z hz
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · subst h1; simp at hz
    have hpos : 0 < 1 - t := by linarith
    set w : Space n := (1 - t)⁻¹ • (z - t • y) with hw
    have hwB : w ∈ Metric.ball (0 : Space n) r := by
      rw [Metric.mem_ball, dist_zero_right, hw, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hpos)]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [inv_mul_lt_iff₀ hpos]; linarith
    have hz' : z = t • y + (1 - t) • w := by
      rw [hw, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]; abel
    have hmem := hK hy (hB hwB) ht0 hpos.le (add_sub_cancel t 1)
    rw [hz']; exact hmem
  have hball : Metric.ball (t • y) (r * (1 - t)) ⊆ interior K :=
    interior_maximal hsub Metric.isOpen_ball
  have hfr : (frontier K).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty] at h
    rcases isClopen_iff.1 h with h' | h'
    · rw [h'] at hy; exact hy
    · have : Nontrivial (Space n) := by
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        infer_instance
      rw [h'] at hbdd
      exact NormedSpace.unbounded_univ ℝ (Space n) hbdd
  apply (Metric.le_infDist hfr).2
  intro p hp
  by_contra hlt
  push Not at hlt
  have : p ∈ interior K := hball (by rw [Metric.mem_ball, dist_comm]; exact hlt)
  exact (Set.disjoint_left.1 (disjoint_interior_frontier (s := K))) this hp
