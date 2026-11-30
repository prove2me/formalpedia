-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.kestenSmallIndependentBlockSumBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:23:50.056855+00:00
-- url     : https://prove2.me/submissions/db878442-f16e-4f53-a646-af39f1a6f2ca

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat → Omega → Real) (hm : ∀ i,Measurable (Z i))
    (hi : iIndepFun Z P) (hnon : ∀ i w,0 ≤ Z i w)
    (x : Real) (hx : 0 < x) (q : Real) (hq : q ≤ 1/4)
    (hLaw : ∀ i,(P {w | Z i w < x}).toReal=q)
    (m : Nat) (hmpos : 0 < m) :
    P {w | (∑ i ∈ Finset.range m,Z i w) < (m:Real)*x/2} ≤
      ENNReal.ofReal (16*q/(m:Real)) := by
  classical
  let B (i : Nat) (w : Omega) : Real := if Z i w<x then 1 else 0
  let C (w : Omega) := ∑ i ∈ Finset.range m,B i w
  have hB (i : Nat) : Measurable (B i) :=
    measurable_const.ite (measurableSet_lt (hm i) measurable_const) measurable_const
  have hB0 (i : Nat) (w : Omega) : 0 ≤ B i w := by dsimp [B]; split <;> norm_num
  have hB1 (i : Nat) (w : Omega) : B i w ≤ 1 := by dsimp [B]; split <;> norm_num
  have hBL2 (i : Nat) : MemLp (B i) 2 P := by
    apply MemLp.of_bound (hB i).aestronglyMeasurable 1
    exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hB0 i w)]; exact hB1 i w
  have hBInt (i : Nat) : Integrable (B i) P :=
    (integrable_const (1:Real)).mono' (hB i).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hB0 i w)]; exact hB1 i w)
  have hBI : iIndepFun B P :=
    hi.comp (fun _ z => if z<x then (1:Real) else 0)
      (fun _ => measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const)
  have hMean (i : Nat) : (∫ w,B i w ∂P)=q := by
    have he : B i={w | Z i w<x}.indicator (1:Omega→Real) := by
      funext w
      simp [B,Set.indicator]
    rw [he,integral_indicator_one (measurableSet_lt (hm i) measurable_const)]
    exact hLaw i
  have hVar (i : Nat) : variance (B i) P ≤ q := by
    have he : (B i)^2=B i := by
      funext w
      change (B i w)^2=B i w
      dsimp [B]
      split <;> norm_num
    calc
      _ ≤ ∫ w, ((B i)^2) w ∂P := variance_le_expectation_sq (hB i).aestronglyMeasurable
      _ = q := by rw [he]; exact hMean i
  have hC0 (w : Omega) : 0 ≤ C w := Finset.sum_nonneg fun i _ => hB0 i w
  have hC1 (w : Omega) : C w ≤ (m:Real) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m,(1:Real) := Finset.sum_le_sum fun i _ => hB1 i w
      _ = _ := by simp
  have hCmeas : Measurable C := Finset.measurable_fun_sum _ fun i _ => hB i
  have hCL2 : MemLp C 2 P := by
    apply MemLp.of_bound hCmeas.aestronglyMeasurable (m:Real)
    exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hC0 w)]; exact hC1 w
  have hCM : (∫ w,C w ∂P)=(m:Real)*q := by
    dsimp [C]
    rw [integral_finsetSum _ (fun i _ => hBInt i)]
    simp [hMean]
  have hCV : variance C P ≤ (m:Real)*q := by
    change variance (fun w => ∑ i ∈ Finset.range m,B i w) P ≤ _
    have he : (fun w => ∑ i ∈ Finset.range m,B i w) = ∑ i ∈ Finset.range m,B i := by
      funext w
      simp
    rw [he,IndepFun.variance_sum (fun i _ => hBL2 i)
      (fun i _ j _ hij => hBI.indepFun hij)]
    calc
      _ ≤ ∑ _i ∈ Finset.range m,q := Finset.sum_le_sum fun i _ => hVar i
      _ = _ := by simp
  have hmR : 0 < (m:Real) := by exact_mod_cast hmpos
  have hSub : {w | (∑ i ∈ Finset.range m,Z i w)<(m:Real)*x/2} ⊆
      {w | (m:Real)/4 ≤ |C w-(∫ v,C v ∂P)|} := by
    intro w hw
    change (∑ i ∈ Finset.range m,Z i w)<(m:Real)*x/2 at hw
    have hS : ((m:Real)-C w)*x ≤ ∑ i ∈ Finset.range m,Z i w := by
      have h : (∑ i ∈ Finset.range m,(1-B i w)*x) ≤ ∑ i ∈ Finset.range m,Z i w := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp [B]
        split
        · simpa using hnon i w
        · rename_i hh
          simpa using le_of_not_gt hh
      rw [← Finset.sum_mul,Finset.sum_sub_distrib] at h
      simpa [C] using h
    have hh : (m:Real)/2<C w := by nlinarith
    change (m:Real)/4 ≤ |C w-(∫ v,C v ∂P)|
    rw [hCM]
    have hmq : (m:Real)*q≤(m:Real)/4 := by nlinarith
    exact (show (m:Real)/4≤C w-(m:Real)*q by linarith).trans (le_abs_self _)
  calc
    _ ≤ P {w | (m:Real)/4 ≤ |C w-(∫ v,C v ∂P)|} := measure_mono hSub
    _ ≤ ENNReal.ofReal (variance C P/((m:Real)/4)^2) :=
      meas_ge_le_variance_div_sq hCL2 (by positivity)
    _ ≤ ENNReal.ofReal (16*q/(m:Real)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ((m:Real)*q)/((m:Real)/4)^2 :=
          div_le_div_of_nonneg_right hCV (sq_nonneg _)
        _ = _ := by field_simp [hmR.ne']; ring
