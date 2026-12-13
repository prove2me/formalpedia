-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedPathsHaveNoPositiveJumps
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:50:10.517362+00:00
-- url     : https://prove2.me/submissions/70e2ef1c-8b1f-4c9c-936b-ec00ecc06852

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (δ b x : ℝ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ l : ℝ, 0 < t →
      Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l) → U t ω ≤ l := by
  filter_upwards [hU.2.2] with ω he
  let f : ℝ → ℝ := fun s => if b < U s.toNNReal ω then 1 else 0
  have hu : Measurable (fun s : ℝ => U s.toNNReal ω) :=
    hU.2.1.1.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hf : Measurable f :=
    measurable_const.ite (measurableSet_lt measurable_const hu) measurable_const
  have hi (y z : ℝ) : IntervalIntegrable f volume y z :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hf.aestronglyMeasurable
      (Eventually.of_forall fun s => by by_cases hs : b < U s.toNNReal ω <;> simp [f,hs])
  let C : ℝ≥0 → ℝ := fun s => δ * ∫ r in (0 : ℝ)..(s : ℝ), f r
  have hc : Continuous C :=
    continuous_const.mul ((intervalIntegral.continuous_primitive hi 0).comp continuous_subtype_val)
  intro t l ht hl
  have hL : Tendsto (fun s => X.X s ω) (𝓝[<] t) (𝓝 (l + C t - x)) := by
    have hC : Tendsto C (𝓝[<] t) (𝓝 (C t)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine (hl.add hC).sub (tendsto_const_nhds (x := x)) |>.congr ?_
    intro s
    change U s ω + C s - x = X.X s ω
    rw [he s]
    dsimp [C,f]
    ring
  have hh := X.noPosJumps ω t (l + C t - x) ht hL
  have hEq : U t ω = x + X.X t ω - C t := he t
  linarith
