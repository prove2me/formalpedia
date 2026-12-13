-- Prove2me | solution 1 for RefractedLevy2010.Bridges.exponentialScaleTailCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:43:16.759702+00:00
-- url     : https://prove2.me/submissions/1386235b-0eea-48d2-91b9-cbdbffae93ad

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_24.hex_b2.Thm_RefractedLevy2010_Bridges_exponentialScaleDerivative

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal BigOperators Topology
noncomputable section

theorem solution {ι : Type*} [Fintype ι] (D θ : ι → ℝ) (W : ℝ → ℝ)
    (hW : ∀ t ≥ (0:ℝ), W t = ∑ i,D i*Real.exp (θ i*t))
    (r b : ℝ) (hb : 0 ≤ b) (hr : ∀ i, θ i < r) :
    r*Real.exp (r*b)*tailLaplace (deriv W) r b =
      r*∑ i,D i*θ i*Real.exp (θ i*b)/(r-θ i) := by
  let F (i : ι) (t : ℝ) := D i*θ i*Real.exp ((θ i-r)*t)
  have hF (i : ι) : IntegrableOn (F i) (Ioi b) :=
    (integrableOn_exp_mul_Ioi (sub_neg.mpr (hr i)) b).const_mul _
  have hEq : EqOn (fun t => Real.exp (-r*t)*deriv W t) (fun t => ∑ i,F i t) (Ioi b) := by
    intro t ht
    change Real.exp (-r*t)*deriv W t = ∑ i,F i t
    rw [Bridges.exponentialScaleDerivative D θ W hW t (hb.trans_lt ht),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [F]
    have he : (θ i-r)*t = -r*t+θ i*t := by ring
    rw [he,Real.exp_add]
    ring
  rw [tailLaplace,setIntegral_congr_fun measurableSet_Ioi hEq,integral_finsetSum _ (fun i _ => hF i),
      mul_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [F]
  rw [integral_const_mul,integral_exp_mul_Ioi (sub_neg.mpr (hr i))]
  have he : Real.exp (r*b)*Real.exp ((θ i-r)*b) = Real.exp (θ i*b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hn : -(Real.exp ((θ i-r)*b))/(θ i-r) = Real.exp ((θ i-r)*b)/(r-θ i) := by
    rw [show θ i-r=-(r-θ i) by ring,neg_div_neg_eq]
  rw [hn,div_eq_mul_inv,div_eq_mul_inv]
  calc
    _ = (D i*θ i)*(Real.exp (r*b)*Real.exp ((θ i-r)*b))*(r-θ i)⁻¹ := by ring
    _ = _ := by rw [he]
