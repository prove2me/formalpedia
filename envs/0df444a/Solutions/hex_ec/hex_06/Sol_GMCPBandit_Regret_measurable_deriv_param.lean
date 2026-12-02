-- Prove2me | solution 1 for GMCPBandit.Regret.measurable_deriv_param
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:04:12.171168+00:00
-- url     : https://prove2.me/submissions/9487326a-93e7-4b5b-82a6-3496eb1e35c2

import Mathlib

open MeasureTheory Filter Topology


theorem solution {α : Type*} [MeasurableSpace α] (Φ : α → ℝ → ℝ)
    (hΦ : Measurable (Function.uncurry Φ)) (hd : ∀ a, Differentiable ℝ (Φ a)) :
    Measurable (fun p : α × ℝ => deriv (Φ p.1) p.2) := by
  set q : ℕ → α × ℝ → ℝ := fun k p => ((k : ℝ) + 1) * (Φ p.1 (p.2 + 1 / ((k : ℝ) + 1)) - Φ p.1 p.2)
  have hq : ∀ k, Measurable (q k) := by
    intro k
    have h1 : Measurable (fun p : α × ℝ => Φ p.1 (p.2 + 1 / ((k : ℝ) + 1))) :=
      hΦ.comp (measurable_fst.prodMk (measurable_snd.add_const _))
    have h2 : Measurable (fun p : α × ℝ => Φ p.1 p.2) := hΦ.comp (measurable_fst.prodMk measurable_snd)
    exact (h1.sub h2).const_mul _
  refine measurable_of_tendsto_metrizable hq ?_
  rw [tendsto_pi_nhds]
  intro p
  have hs := ((hd p.1) p.2).hasDerivAt.tendsto_slope_zero_right
  have hseq : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall (fun k => Set.mem_Ioi.mpr (by positivity))
  have := hs.comp hseq
  refine this.congr (fun k => ?_)
  simp only [Function.comp_apply, q, smul_eq_mul, one_div, inv_inv]

