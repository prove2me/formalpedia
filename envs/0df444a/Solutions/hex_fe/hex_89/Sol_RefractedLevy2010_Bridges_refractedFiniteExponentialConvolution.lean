-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedFiniteExponentialConvolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:48:05.311691+00:00
-- url     : https://prove2.me/submissions/b3498b24-a1d7-41e7-802d-6a936a5e81a2

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_79.hex_5f.Thm_RefractedLevy2010_Bridges_exponentialConvolutionPrimitive
import Theorems.hex_24.hex_b2.Thm_RefractedLevy2010_Bridges_exponentialScaleDerivative

open MeasureTheory Set Filter RefractedLevy2010
open scoped BigOperators Topology
noncomputable section

theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ] (D θ : ι → ℝ) (E ρ : κ → ℝ)
    (W V : ℝ → ℝ) (hW : ∀ t ≥ 0,W t=∑ i,D i*Real.exp (θ i*t))
    (hV : ∀ t ≥ 0,V t=∑ j,E j*Real.exp (ρ j*t))
    (hDiff : ∀ i j,θ i ≠ ρ j) (b x : ℝ) (hb : 0 ≤ b) (hbx : b ≤ x) :
    (∫ z in b..x,V (x-z)*deriv W z) = ∑ j,∑ i,
      E j*D i*θ i*(Real.exp (θ i*x)-Real.exp (θ i*b)*Real.exp (ρ j*(x-b)))/(θ i-ρ j) := by
  let F (j : κ) (i : ι) (z : ℝ) :=
    (E j*D i*θ i)*(Real.exp (ρ j*(x-z))*Real.exp (θ i*z))
  have hI (j : κ) (i : ι) : IntervalIntegrable (F j i) volume b x :=
    (by dsimp [F]; fun_prop : Continuous (F j i)).intervalIntegrable _ _
  have hEq : (∫ z in b..x,V (x-z)*deriv W z) = ∫ z in b..x,∑ j,∑ i,F j i z := by
    apply intervalIntegral.integral_congr_ae
    apply Eventually.of_forall
    intro z hz
    have hz' : z ∈ Ioc b x := uIoc_of_le hbx ▸ hz
    rw [hV _ (sub_nonneg.mpr hz'.2),
      Bridges.exponentialScaleDerivative D θ W hW z (hb.trans_lt hz'.1),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [F]
    ring
  rw [hEq,intervalIntegral.integral_finsetSum (fun _ _ => (by dsimp only [F]; fun_prop : Continuous (fun z => ∑ i,F _ i z)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_finsetSum (fun i _ => hI j i)]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul,Bridges.exponentialConvolutionPrimitive (θ i) (ρ j) b x (hDiff i j)]
  ring
