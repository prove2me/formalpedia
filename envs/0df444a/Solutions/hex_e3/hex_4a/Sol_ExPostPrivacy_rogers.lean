-- Prove2me | solution 1 for ExPostPrivacy.rogers
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:27:44.684459+00:00
-- url     : https://prove2.me/submissions/0312b442-df50-4b7b-a683-0f89c6b887a9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_69.hex_a3.Thm_ExPostPrivacy_concentrated
import Theorems.hex_58.hex_21.Thm_ExPostPrivacy_conversion
import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp
open scoped ENNReal NNReal
open ExPostPrivacy

theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (u d : Rate R Y) (ρ δ : ℝ) (hr : 0 < ρ) (hd : 0 ≤ δ)
    (β : ℝ) (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ x x', adj x x' → Joint P x x' c u d ρ δ) :
    let M := output P A (shared c u d ρ δ)
    (∀ x, IsProbabilityMeasure (M x)) ∧
    ContinualCounting.IsApproxDP adj M (ρ + 2 * Real.sqrt (2 * ρ * Real.log (1/β))) (δ + β) := by
  let M := output P A (shared c u d ρ δ)
  by_cases hd' : δ ≤ 1
  · obtain ⟨hp,hz⟩ := concentrated adj P A c u d ρ δ hr hd hd' hs
    refine ⟨hp, ?_⟩
    have he : ExPostPrivacy.convert ρ β ≤ ρ + 2 * Real.sqrt (2 * ρ * Real.log (1/β)) := by
      have hl : 0 ≤ Real.log (1/β) :=
        Real.log_nonneg ((le_div_iff₀ hb).mpr (by simpa using hb'.le))
      unfold ExPostPrivacy.convert
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hl)) (by norm_num))
    intro x x' ha S hS
    exact (conversion adj M hp ρ δ β hr.le hd hb hb' hz x x' ha S hS).trans
      (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he)) _) le_rfl)
  · have hctx (n : ℕ) : Measurable (context (R := R) (Y := Y) n) := by
      unfold context
      fun_prop
    have hgate (n : ℕ) : MeasurableSet {w | shared c u d ρ δ n w} := by
      have hpaid : Measurable (paid c n) := by
        unfold paid
        exact Finset.measurable_fun_sum _ (fun i _ =>
          (c.meas i).comp ((hctx i).prodMk (measurable_pi_apply i).snd))
      have hdq : Measurable (quote d n) := by
        unfold quote
        exact Finset.measurable_fun_sum _ (fun i _ => (d.meas i).comp (hctx i))
      exact (measurableSet_lt hpaid measurable_const).inter
        ((measurableSet_le (hpaid.add ((u.meas n).comp (hctx n))) measurable_const).inter
          (measurableSet_le hdq measurable_const))
    have hmask : Measurable (mask (shared c u d ρ δ)) := by
      apply measurable_pi_lambda
      intro n
      have hset : MeasurableSet {w | allowed (shared c u d ρ δ) n w} := by
        simp only [allowed, Set.setOf_forall]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hgate i
      exact Measurable.ite hset (measurable_inl.comp (measurable_pi_apply n)) measurable_const
    have hp (x : X) : IsProbabilityMeasure (M x) := by
      haveI : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
      exact Measure.isProbabilityMeasure_map hmask.aemeasurable
    refine ⟨hp, ?_⟩
    intro x x' ha S hS
    haveI := hp x
    exact (prob_le_one (μ := M x) (s := S)).trans (le_add_left
      (ENNReal.one_le_ofReal.mpr (by linarith : 1 ≤ δ + β)))
