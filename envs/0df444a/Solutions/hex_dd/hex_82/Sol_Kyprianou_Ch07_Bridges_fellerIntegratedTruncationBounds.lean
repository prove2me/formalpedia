-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.fellerIntegratedTruncationBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:15:11.366362+00:00
-- url     : https://prove2.me/submissions/24aea62a-d3a7-4a14-bf0f-ee326fd6332e

import Theorems.hex_08.hex_18.Thm_Kyprianou_Ch07_Bridges_fellerTruncatedRatiosPointwiseBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution (F : Measure Real) [IsProbabilityMeasure F]
    (a : Nat → Real) (ha : ∀ n, 0 < a n)
    (hr : Monotone (fun n => a n / ((n:Real)+1)))
    (hat : Tendsto a atTop atTop)
    (hRate : Tendsto (fun n => a n / ((n:Real)+1)) atTop atTop)
    (hNon : ∀ᵐ x ∂F, 0 ≤ x)
    (hTail : (∑' n : Nat,F (Ioi (a n))) < ⊤) :
    let f (n : Nat) (x : Real) := if x ≤ a n then x/a n else 0
    Tendsto (fun n : Nat => ∫⁻ x,ENNReal.ofReal (((n:Real)+1)*f n x) ∂F)
      atTop (nhds 0) ∧
    (∑' n : Nat,∫⁻ x,ENNReal.ofReal ((f n x)^2) ∂F) < ⊤ := by
  classical
  dsimp only
  let f (n : Nat) (x : Real) := if x ≤ a n then x/a n else 0
  let C (x : Real) : ENNReal := 1+∑' n : Nat, (if a n < x then 1 else 0)
  let H (n : Nat) (x : Real) : ENNReal := if a n < x then 1 else 0
  have hH (n : Nat) : Measurable (H n) := by
    exact measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  have hHm (n : Nat) : (∫⁻ x,H n x ∂F)=F (Ioi (a n)) := by
    have he : H n=(Ioi (a n)).indicator (fun _ : Real => (1:ENNReal)) := by
      funext x
      simp [H,Set.indicator]
    rw [he]
    exact lintegral_indicator_one (μ:=F) measurableSet_Ioi
  have hC : (∫⁻ x,C x ∂F) < ⊤ := by
    change (∫⁻ x,(1:ENNReal)+∑' n : Nat,H n x ∂F)<⊤
    rw [lintegral_add_left measurable_const,lintegral_one,measure_univ,
      lintegral_tsum (fun n => (hH n).aemeasurable)]
    simp_rw [hHm]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hTail⟩
  have hf (n : Nat) : Measurable (f n) := by
    exact (measurable_id.div_const (a n)).ite
      (measurableSet_le measurable_id measurable_const) measurable_const
  have hB : ∀ᵐ x ∂F, (∀ n : Nat,ENNReal.ofReal (((n:Real)+1)*f n x)≤C x) ∧
      (∑' n : Nat,ENNReal.ofReal ((f n x)^2))≤2*C x := by
    filter_upwards [hNon] with x hx
    exact Kyprianou.Ch07.Bridges.fellerTruncatedRatiosPointwiseBounds a ha hr hat x hx
  have hLim : ∀ x : Real,Tendsto (fun n : Nat => ENNReal.ofReal (((n:Real)+1)*f n x))
      atTop (nhds 0) := by
    intro x
    have h : Tendsto (fun n : Nat => x*(a n/((n:Real)+1))⁻¹) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hRate)
    have he : (fun n : Nat => x*(a n/((n:Real)+1))⁻¹) =ᶠ[atTop]
        (fun n : Nat => ((n:Real)+1)*f n x) := by
      filter_upwards [tendsto_atTop.1 hat x] with n hn
      dsimp [f]
      rw [if_pos hn]
      field_simp [ne_of_gt (ha n)]
      <;> ring
    simpa using ENNReal.tendsto_ofReal (h.congr' he)
  refine ⟨?_,?_⟩
  · have hh := tendsto_lintegral_of_dominated_convergence (μ:=F)
      (F:=fun n x => ENNReal.ofReal (((n:Real)+1)*f n x)) (f:=fun _ => 0)
      C (fun n => (measurable_const.mul (hf n)).ennreal_ofReal)
      (fun n => hB.mono fun x hx => hx.1 n) hC.ne (Eventually.of_forall hLim)
    change Tendsto (fun n : Nat => ∫⁻ x,ENNReal.ofReal (((n:Real)+1)*f n x) ∂F) atTop (nhds 0)
    simpa only [lintegral_zero] using hh
  · change (∑' n : Nat,∫⁻ x,ENNReal.ofReal ((f n x)^2) ∂F)<⊤
    rw [← lintegral_tsum (fun n => ((hf n).pow_const 2).ennreal_ofReal.aemeasurable)]
    calc
      _ ≤ ∫⁻ x,(2:ENNReal)*C x ∂F := lintegral_mono_ae (hB.mono fun x hx => hx.2)
      _ = 2*(∫⁻ x,C x ∂F) := lintegral_const_mul' _ _ (by norm_num)
      _ < ⊤ := ENNReal.mul_lt_top (by norm_num) hC
