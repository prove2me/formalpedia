-- Prove2me | solution 1 for KLP2012.Bridges.tiltedMomentStrictVariance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:24:40.76859+00:00
-- url     : https://prove2.me/submissions/baa42540-ca28-4715-8570-1c652c4bd890

import Mathlib
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : 0<μ (Ioi 0))
    (p x : ℝ) (hp : 0<p) (hx : 0<x) :
    let M (n : ℕ) := ∫ t in Ioi (0:ℝ),t^n*Real.exp (-x*t) ∂μ
    0 < M 1 ∧ (M 2)^2≤M 1*M 3 ∧ 0<p^2*M 1+2*p*M 2+M 3 := by
  intro M
  let ν := μ.restrict (Ioi 0)
  let K (n : ℕ) (t : ℝ) := t^n*Real.exp (-x*t)
  have I (n : ℕ) : Integrable (K n) ν :=
    (Noba2018.Periodic.laplaceMixtureDerivative μ n x hx).2
  have hpK (n : ℕ) (t : ℝ) (ht : 0<t) : 0<K n t :=
    mul_pos (pow_pos ht n) (Real.exp_pos _)
  have hn (n : ℕ) : 0≤ᵐ[ν] K n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := μ)] with t ht
    exact (hpK n t ht).le
  have h1 : 0 < M 1 := by
    change 0<(∫ t,K 1 t ∂ν)
    apply (integral_pos_iff_support_of_nonneg_ae (hn 1) (I 1)).2
    have hν : 0<ν (Ioi (0:ℝ)) := by simpa [ν,Measure.restrict_apply measurableSet_Ioi] using hμ
    exact hν.trans_le (measure_mono fun t ht=>(hpK 1 t ht).ne')
  have h2 : 0 ≤ M 2 := integral_nonneg_of_ae (hn 2)
  have h3 : 0 ≤ M 3 := integral_nonneg_of_ae (hn 3)
  let c := M 2/M 1
  have iL : Integrable (fun t => K 3 t + (-2*c)*K 2 t+c^2*K 1 t) ν :=
    ((I 3).add ((I 2).const_mul _)).add ((I 1).const_mul _)
  have hPos : 0≤∫ t,K 3 t+(-2*c)*K 2 t+c^2*K 1 t ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := μ)] with t ht
    have hE : K 3 t+(-2*c)*K 2 t+c^2*K 1 t=(t-c)^2*K 1 t := by
      dsimp [K]; ring
    rw [hE]
    exact mul_nonneg (sq_nonneg _) (hpK 1 t ht).le
  have hSum (n m : ℕ) (k : ℝ) :
      (∫ t,K n t+k*K m t ∂ν) = M n+k*M m := by
    rw [integral_add (I n) ((I m).const_mul k),integral_const_mul]
  have H : 0≤M 3+(-2*c)*M 2+c^2*M 1 := by
    have hA := integral_add ((I 3).add ((I 2).const_mul (-2*c))) ((I 1).const_mul (c^2))
    simp only [Pi.add_apply] at hA
    rw [hA,hSum,integral_const_mul] at hPos
    exact hPos
  refine ⟨h1,?_,?_⟩
  · have hC : c*M 1=M 2 := div_mul_cancel₀ _ h1.ne'
    nlinarith only [mul_nonneg h1.le H,hC,
      congrArg (fun z=>c*M 1*z) hC,congrArg (fun z=>M 2*z) hC]
  · nlinarith only [mul_pos (sq_pos_of_pos hp) h1, mul_nonneg (show 0≤2*p by positivity) h2,h3]
