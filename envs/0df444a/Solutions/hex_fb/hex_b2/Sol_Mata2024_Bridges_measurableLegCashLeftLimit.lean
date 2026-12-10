-- Prove2me | solution 1 for Mata2024.Bridges.measurableLegCashLeftLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:40:49.305521+00:00
-- url     : https://prove2.me/submissions/351fe9eb-59c7-45b4-ac2e-641948361740

import Mathlib
open MeasureTheory Set Filter Function
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (G : ℝ≥0×Ω → ℝ) (hG : Measurable G)
    (T : Ω → ℝ≥0) (hT : Measurable T) :
    let q (ω : Ω) (n : ℕ) := ((T ω : ℝ)-(1:ℝ)/((n : ℝ)+1)).toNNReal
    let l (ω : Ω) := if T ω = 0 then 0 else limUnder atTop (fun n => G (q ω n,ω))
    Measurable l ∧
      ∀ ω (A : StieltjesFunction ℝ), (∀ t < 0, A t = 0) →
        (∀ s : ℝ≥0, s < T ω → G (s,ω) = A (s : ℝ)) → l ω = leftLim A (T ω : ℝ) := by
  dsimp only
  let q (ω : Ω) (n : ℕ) := ((T ω : ℝ)-(1:ℝ)/((n : ℝ)+1)).toNNReal
  let l (ω : Ω) := if T ω = 0 then 0 else limUnder atTop (fun n => G (q ω n,ω))
  have hq (n : ℕ) : Measurable (fun ω => q ω n) :=
    measurable_real_toNNReal.comp ((measurable_coe_nnreal_real.comp hT).sub_const _)
  have hg (n : ℕ) : Measurable (fun ω => G (q ω n,ω)) :=
    hG.comp ((hq n).prodMk measurable_id)
  refine ⟨Measurable.ite (measurableSet_eq_fun hT measurable_const) measurable_const
    (StronglyMeasurable.limUnder (l := atTop) (fun n => (hg n).stronglyMeasurable)).measurable,?_⟩
  intro ω A hn hA
  change l ω = _
  by_cases hh : T ω = 0
  · have hL : leftLim A 0 = 0 := by
      apply leftLim_eq_of_tendsto
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(self_mem_nhdsWithin : ∀ᶠ u in 𝓝[<] (0:ℝ), u ∈ Iio (0:ℝ))] with x hx
      exact (hn x hx).symm
    simp [l,hh,hL]
  · have hp : 0 < T ω := bot_lt_iff_ne_bot.mpr hh
    have hlt (n : ℕ) : q ω n < T ω := by
      rw [← NNReal.coe_lt_coe]
      change (↑(((T ω : ℝ)-(1:ℝ)/((n : ℝ)+1)).toNNReal) : ℝ) < _
      rw [Real.coe_toNNReal']
      exact max_lt (sub_lt_self _ (by positivity)) (by exact_mod_cast hp)
    have hconv : Tendsto (fun n => (q ω n : ℝ)) atTop (𝓝[<] (T ω : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,Eventually.of_forall (fun n => show (q ω n : ℝ) < (T ω : ℝ) from by
          exact_mod_cast hlt n)⟩
      have H : Tendsto (fun n : ℕ => (1:ℝ)/((n : ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have H' := ((tendsto_const_nhds (x := (T ω : ℝ))).sub H).max
        (tendsto_const_nhds (x := (0:ℝ)))
      simpa only [q,Real.coe_toNNReal',sub_zero,max_eq_left (T ω).coe_nonneg] using H'
    simpa only [l,if_neg hh,hA _ (hlt _),Function.comp_def] using ((A.mono.tendsto_leftLim (T ω : ℝ)).comp hconv).limUnder_eq
