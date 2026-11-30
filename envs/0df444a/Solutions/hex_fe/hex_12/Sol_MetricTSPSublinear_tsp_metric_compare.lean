-- Prove2me | solution 1 for MetricTSPSublinear.tsp_metric_compare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:39:29.808132+00:00
-- url     : https://prove2.me/submissions/99aa2dc4-5eb6-4b99-b75f-8b69faecfad0

import Definitions.hex_fa.hex_29.Def_MetricTSP_model

theorem solution {n : ℕ} (d d' : Fin n → Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hd0 : ∀ u v, 0 ≤ d u v) (hle : ∀ u v, d u v ≤ d' u v) (hle' : ∀ u v, d' u v ≤ c * d u v) :
    MetricTSP.tspOpt d ≤ MetricTSP.tspOpt d' ∧ MetricTSP.tspOpt d' ≤ c * MetricTSP.tspOpt d := by
  have hne : ∀ e : Fin n → Fin n → ℝ,
      ({t : ℝ | ∃ π : Equiv.Perm (Fin n), t = MetricTSP.tourCost e π}).Nonempty :=
    fun e => ⟨_, Equiv.refl _, rfl⟩
  have hbdd : ∀ e : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ e u v) →
      BddBelow {t : ℝ | ∃ π : Equiv.Perm (Fin n), t = MetricTSP.tourCost e π} := by
    intro e he
    refine ⟨0, ?_⟩
    rintro t ⟨π, rfl⟩
    exact Finset.sum_nonneg (fun i _ => he _ _)
  have hd0' : ∀ u v, 0 ≤ d' u v := fun u v => (hd0 u v).trans (hle u v)
  have hle_tour : ∀ π, MetricTSP.tourCost d π ≤ MetricTSP.tourCost d' π :=
    fun π => Finset.sum_le_sum (fun i _ => hle _ _)
  have hle_tour' : ∀ π, MetricTSP.tourCost d' π ≤ c * MetricTSP.tourCost d π := by
    intro π
    unfold MetricTSP.tourCost
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hle' _ _)
  have hopt : ∀ e : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ e u v) → ∀ π,
      MetricTSP.tspOpt e ≤ MetricTSP.tourCost e π :=
    fun e he π => csInf_le (hbdd e he) ⟨π, rfl⟩
  refine ⟨?_, ?_⟩
  · unfold MetricTSP.tspOpt
    refine le_csInf (hne d') ?_
    rintro t ⟨π, rfl⟩
    exact (hopt d hd0 π).trans (hle_tour π)
  · refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hε' : 0 < ε / (c + 1) := div_pos hε (by linarith)
    obtain ⟨t, ⟨π, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne d)
      (show MetricTSP.tspOpt d < MetricTSP.tspOpt d + ε / (c + 1) by linarith)
    have h1 := (hopt d' hd0' π).trans (hle_tour' π)
    have h2 : c * MetricTSP.tourCost d π ≤ c * (MetricTSP.tspOpt d + ε / (c + 1)) :=
      mul_le_mul_of_nonneg_left hlt.le hc
    have h3 : c * (ε / (c + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
