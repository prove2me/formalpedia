-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.critical_elliptic_gradient_control
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:17:26.314651+00:00
-- url     : https://prove2.me/submissions/762a1dfb-1645-46f5-9dee-351e9957a82a

import Definitions.hex_cf.hex_3b.Def_Chemotaxis_Paper2_IntervalDomainMCriticalLpSeed
import Definitions.hex_43.hex_08.Def_Chemotaxis_Paper2_IntervalDomainMFlux
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Theorems.hex_48.hex_de.Thm_Chemotaxis_Paper2_IntervalDomainM_elliptic_multiplier_ibp_identity_eta

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma Psi_beta_lt_self {beta : ℝ} (hbeta : 0 < beta) :
    Psi_beta beta < beta := by
  unfold Psi_beta
  have hden_pos : 0 < 1 + beta := by linarith
  have hbase_pos : 0 < beta / (1 + beta) := div_pos hbeta hden_pos
  have hbase_lt_one : beta / (1 + beta) < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  calc
    (beta / (1 + beta)) ^ (1 + beta) < beta / (1 + beta) :=
      Real.rpow_lt_self_of_lt_one hbase_pos hbase_lt_one (by linarith)
    _ < beta := by
      rw [div_lt_iff₀ hden_pos]
      nlinarith
lemma Theta_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Theta_beta beta := by
  unfold Theta_beta
  positivity
lemma Theta_beta_zero :
    Theta_beta 0 = 1 := by
  norm_num [Theta_beta]
lemma Theta_beta_pos_of_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 < Theta_beta beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
    norm_num
  · exact Theta_beta_pos (lt_of_le_of_ne hbeta (Ne.symm hzero))
lemma Theta_beta_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 ≤ Theta_beta beta := by
  exact (Theta_beta_pos_of_nonneg hbeta).le
lemma Psi_beta_eq_beta_mul_Theta_beta {beta : ℝ} (hbeta : 0 < beta) :
    Psi_beta beta = beta * Theta_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  unfold Psi_beta Theta_beta
  rw [Real.div_rpow hbeta.le hden_pos.le]
  rw [show 1 + beta = beta + 1 by ring]
  rw [Real.rpow_add_one hbeta.ne' beta]
  have hden_nonneg : 0 ≤ beta + 1 := by linarith
  rw [Real.rpow_neg hden_nonneg]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos (by linarith : 0 < beta + 1) (beta + 1))]
lemma Theta_beta_lt_one {beta : ℝ} (hbeta : 0 < beta) :
    Theta_beta beta < 1 := by
  have h := Psi_beta_lt_self hbeta
  rw [Psi_beta_eq_beta_mul_Theta_beta hbeta] at h
  rw [← div_self (ne_of_gt hbeta)]
  rw [lt_div_iff₀ hbeta]
  rwa [mul_comm]
lemma Theta_beta_le_one {beta : ℝ} (hbeta : 0 ≤ beta) :
    Theta_beta beta ≤ 1 := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
  · exact le_of_lt (Theta_beta_lt_one (lt_of_le_of_ne hbeta (Ne.symm hzero)))
/-- Direct scalar form of Paper2 Lemma 2.5, without going through the
theorem-shaped `Prop` wrapper. -/
theorem Lemma_2_5_direct
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    beta * v / (1 + v) ^ (1 + beta) ≤ Psi_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  have hvden_pos : 0 < 1 + v := by linarith
  have hweights : 1 / (1 + beta) + beta / (1 + beta) = 1 := by
    field_simp [ne_of_gt hden_pos]
  have hgm :=
    Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ 1 / (1 + beta) by positivity)
      (show 0 ≤ beta / (1 + beta) by positivity)
      (mul_nonneg hbeta.le hv.le)
      (show 0 ≤ (1 : ℝ) by norm_num)
      hweights
      (p₁ := beta * v) (p₂ := 1)
  have hgm' :
      (beta * v) ^ (1 / (1 + beta)) ≤ beta * (1 + v) / (1 + beta) := by
    calc
      (beta * v) ^ (1 / (1 + beta))
          ≤ beta / (beta + 1) + (beta + 1)⁻¹ * (beta * v) := by
            simpa [Real.one_rpow, one_div, add_comm] using hgm
      _ = beta * (1 + v) / (1 + beta) := by
            field_simp [ne_of_gt hden_pos]
            ring
  have hpow :=
    Real.rpow_le_rpow
      (Real.rpow_nonneg (mul_nonneg hbeta.le hv.le) _)
      hgm' (show 0 ≤ 1 + beta by linarith)
  have hleft_eq :
      ((beta * v) ^ (1 / (1 + beta))) ^ (1 + beta) = beta * v := by
    rw [← Real.rpow_mul (mul_nonneg hbeta.le hv.le)]
    have hprod : 1 / (1 + beta) * (1 + beta) = 1 := by
      field_simp [ne_of_gt hden_pos]
    rw [hprod, Real.rpow_one]
  have hrhs_eq :
      (beta * (1 + v) / (1 + beta)) ^ (1 + beta) =
        Psi_beta beta * (1 + v) ^ (1 + beta) := by
    have hbase : beta * (1 + v) / (1 + beta) = (beta / (1 + beta)) * (1 + v) := by
      ring
    rw [hbase]
    rw [Real.mul_rpow (div_nonneg hbeta.le hden_pos.le) hvden_pos.le]
    rfl
  have hmain : beta * v ≤ Psi_beta beta * (1 + v) ^ (1 + beta) := by
    rw [hleft_eq, hrhs_eq] at hpow
    exact hpow
  have hden_rpow_pos : 0 < (1 + v) ^ (1 + beta) :=
    Real.rpow_pos_of_pos hvden_pos _
  exact (div_le_iff₀ hden_rpow_pos).mpr hmain
/-- Normalized `Theta_beta` form of Paper2 Lemma 2.5.  This is the same sharp
bound after dividing the Lemma 2.5 expression by the positive parameter
`beta`. -/
theorem Lemma_2_5_normalized_Theta_bound
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    v / (1 + v) ^ (1 + beta) ≤ Theta_beta beta := by
  have h :=
    Chemotaxis.Paper2.Lemma_2_5_direct (beta := beta) (v := v) hbeta hv
  rw [Psi_beta_eq_beta_mul_Theta_beta hbeta] at h
  have hmul :
      beta * (v / (1 + v) ^ (1 + beta)) ≤
        beta * Theta_beta beta := by
    simpa [mul_div_assoc] using h
  exact le_of_mul_le_mul_left hmul hbeta
end
end Chemotaxis.Paper2
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalFullKernelRegularity
/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem deriv_v_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Set.Icc (0 : ℝ) 1) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2
  have hdw0 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    let X0 : intervalDomain.Point := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hbd : X0 ∈ intervalDomainM.boundary := Or.inl rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Ici (0 : ℝ)) 0 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X0] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (0 : ℝ)] Set.Ici 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, le_of_lt hy⟩
    rwa [derivWithin_congr_set hsets]
  have hdw1 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    let X1 : intervalDomain.Point := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    have hbd : X1 ∈ intervalDomainM.boundary := Or.inr rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Iic (1 : ℝ)) 1 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X1] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (1 : ℝ)] Set.Iic 1 := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_of_lt hy, h⟩
    rwa [derivWithin_congr_set hsets]
  exact deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hV.1 hdw0 hdw1
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem descentVGradient_intervalIntegrable
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ r *
        |deriv (intervalDomainLift (v t)) x| ^ 2 *
        (1 + intervalDomainLift (v t) x) ^ (-eta)) volume 0 1 := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU := solution_lift_continuousOn_Icc hsol ht
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdV := deriv_v_continuousOn_Icc hsol ht0 htT
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg := lift_v_nonneg_Icc hsol ht0 htT
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact ((hU.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul
    (hdV.abs.pow 2)).mul
    ((continuousOn_const.add hV).rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + intervalDomainLift (v t) x by
        linarith [hVnonneg x hx]))))
theorem descentMixed_intervalIntegrable
    {p : CM2Params} {T t r beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ (r - 1) *
        |deriv (intervalDomainLift (u t)) x| *
        |deriv (intervalDomainLift (v t)) x| *
        (1 + intervalDomainLift (v t) x) ^ (-beta)) volume 0 1 := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hU := hU2.continuousOn
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdU := (deriv_lift_contDiffOn_one_Icc hU2
    (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
    (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
  have hdV := deriv_v_continuousOn_Icc hsol ht0 htT
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg := lift_v_nonneg_Icc hsol ht0 htT
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact ((((hU.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul hdU.abs).mul hdV.abs).mul
    ((continuousOn_const.add hV).rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + intervalDomainLift (v t) x by
        linarith [hVnonneg x hx])))))
theorem descentVGradient_nonneg_of_solution
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 ≤ descentVGradient r eta u v t := by
  unfold descentVGradient
  exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
    mul_nonneg
      (mul_nonneg (Real.rpow_nonneg
        (lift_u_pos_Icc hsol ht0 htT x hx).le r) (sq_nonneg _))
      (Real.rpow_nonneg (by
        have hv := lift_v_nonneg_Icc hsol ht0 htT x hx
        linarith) _))
theorem theta_sub_one_bound
    {eta V : ℝ} (heta : 1 ≤ eta) (hV : 0 ≤ V) :
    V * (1 + V) ^ (-eta) ≤ Theta_beta (eta - 1) := by
  have hbase : 0 < 1 + V := by linarith
  rw [Real.rpow_neg hbase.le]
  change V / (1 + V) ^ eta ≤ Theta_beta (eta - 1)
  have hb : 0 ≤ eta - 1 := by linarith
  rcases lt_or_eq_of_le hb with hbpos | hbzero
  · by_cases hV0 : V = 0
    · subst V
      simp [Theta_beta_nonneg hb]
    · have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
      simpa [show 1 + (eta - 1) = eta by ring] using
        Lemma_2_5_normalized_Theta_bound hbpos hVpos
  · have heta : eta = 1 := by linarith
    rw [heta, show (1 : ℝ) - 1 = 0 by ring, Theta_beta_zero, Real.rpow_one]
    exact (div_le_one hbase).2 (by linarith)
theorem descent_pointwise_young
    {U UX VX B C eps pExp r beta : ℝ}
    (hU : 0 < U) (hB : 0 < B) (heps : 0 < eps) :
    C * (U ^ (r - 1) * |UX| * |VX| * B ^ (-beta)) ≤
      eps * (U ^ (pExp - 2) * |UX| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U ^ (2 * r - pExp) * |VX| ^ 2 * B ^ (-(2 * beta))) := by
  let X := U ^ ((pExp - 2) / 2) * |UX|
  let Y := C * U ^ (r - pExp / 2) * |VX| * B ^ (-beta)
  have hyoung : X * Y ≤ eps * X ^ 2 + Y ^ 2 / (4 * eps) := by
    have h4 : 0 < 4 * eps := by positivity
    have hsquare : 0 ≤ (2 * eps * X - Y) ^ 2 / (4 * eps) := by positivity
    have hid : eps * X ^ 2 + Y ^ 2 / (4 * eps) - X * Y =
        (2 * eps * X - Y) ^ 2 / (4 * eps) := by
      field_simp
      ring
    linarith
  have hXY : X * Y = C * (U ^ (r - 1) * |UX| * |VX| * B ^ (-beta)) := by
    dsimp [X, Y]
    have hp : U ^ ((pExp - 2) / 2) * U ^ (r - pExp / 2) = U ^ (r - 1) := by
      rw [← Real.rpow_add hU]
      congr 1
      ring
    rw [show U ^ ((pExp - 2) / 2) * |UX| *
        (C * U ^ (r - pExp / 2) * |VX| * B ^ (-beta)) =
      C * (U ^ ((pExp - 2) / 2) * U ^ (r - pExp / 2)) *
        |UX| * |VX| * B ^ (-beta) by ring, hp]
    ring
  have hX2 : X ^ 2 = U ^ (pExp - 2) * |UX| ^ 2 := by
    dsimp [X]
    rw [mul_pow, ← Real.rpow_mul_natCast hU.le ((pExp - 2) / 2) 2]
    congr 1
    ring_nf
  have hY2 : Y ^ 2 / (4 * eps) =
      (C ^ 2 / (4 * eps)) *
        (U ^ (2 * r - pExp) * |VX| ^ 2 * B ^ (-(2 * beta))) := by
    dsimp [Y]
    have hUpow : (U ^ (r - pExp / 2)) ^ (2 : ℕ) = U ^ (2 * r - pExp) := by
      rw [← Real.rpow_mul_natCast hU.le]
      congr 1
      ring
    have hBpow : (B ^ (-beta)) ^ (2 : ℕ) = B ^ (-(2 * beta)) := by
      rw [← Real.rpow_mul_natCast hB.le]
      congr 1
      ring
    rw [show (C * U ^ (r - pExp / 2) * |VX| * B ^ (-beta)) ^ 2 =
      C ^ 2 * (U ^ (r - pExp / 2)) ^ 2 * |VX| ^ 2 *
        (B ^ (-beta)) ^ 2 by ring, hUpow, hBpow]
    ring
  calc
    C * (U ^ (r - 1) * |UX| * |VX| * B ^ (-beta)) = X * Y := hXY.symm
    _ ≤ eps * X ^ 2 + Y ^ 2 / (4 * eps) := hyoung
    _ = eps * (U ^ (pExp - 2) * |UX| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U ^ (2 * r - pExp) * |VX| ^ 2 * B ^ (-(2 * beta))) := by
      rw [hX2, hY2]
theorem descentMixed_young_beta
    {p : CM2Params} {T t pExp r C eps beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (heps : 0 < eps) :
    C * descentMixed r beta u v t ≤
      eps * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          descentVGradient (2 * r - pExp) (2 * beta) u v t := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    simpa [V] using lift_v_nonneg_Icc hsol ht0 htT
  have hDint : IntervalIntegrable (fun x =>
      U x ^ (pExp - 2) * |deriv U x| ^ 2) volume 0 1 := by
    have hU2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
    have hdU := (deriv_lift_contDiffOn_one_Icc hU2
      (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
      (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (hU2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul (hdU.abs.pow 2)
  have hMixInt := descentMixed_intervalIntegrable
    (r := r) (beta := beta) hsol ht0 htT
  have hIInt := descentVGradient_intervalIntegrable
    (r := 2 * r - pExp) (eta := 2 * beta) hsol ht0 htT
  unfold descentMixed descentVGradient
  rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hright : IntervalIntegrable (fun x =>
      eps * (U x ^ (pExp - 2) * |deriv U x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U x ^ (2 * r - pExp) * |deriv V x| ^ 2 *
            (1 + V x) ^ (-(2 * beta)))) volume 0 1 :=
    (hDint.const_mul eps).add (hIInt.const_mul (C ^ 2 / (4 * eps)))
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      C * (U x ^ (r - 1) * |deriv U x| * |deriv V x| *
        (1 + V x) ^ (-beta)) ≤
      eps * (U x ^ (pExp - 2) * |deriv U x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U x ^ (2 * r - pExp) * |deriv V x| ^ 2 *
            (1 + V x) ^ (-(2 * beta))) := by
    intro x hx
    simpa [mul_assoc] using descent_pointwise_young
      (U := U x) (UX := deriv U x) (VX := deriv V x) (B := 1 + V x)
      (C := C) (eps := eps) (pExp := pExp) (r := r) (beta := beta)
      (hUpos x hx) (by linarith [hVnonneg x hx]) heps
  calc
    _ ≤ ∫ x in (0 : ℝ)..1,
        eps * (U x ^ (pExp - 2) * |deriv U x| ^ 2) +
          (C ^ 2 / (4 * eps)) *
            (U x ^ (2 * r - pExp) * |deriv V x| ^ 2 *
              (1 + V x) ^ (-(2 * beta))) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hMixInt.const_mul C) hright hpoint
    _ = _ := by
      rw [intervalIntegral.integral_add (hDint.const_mul eps)
        (hIInt.const_mul (C ^ 2 / (4 * eps)))]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem descentSignedMixed_le_descentMixed
    {p : CM2Params} {T t r beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    descentSignedMixed r beta u v t ≤ descentMixed r beta u v t := by
  unfold descentSignedMixed descentMixed
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hU := hU2.continuousOn
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdU := (deriv_lift_contDiffOn_one_Icc hU2
    (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
    (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
  have hdV := deriv_v_continuousOn_Icc hsol ht0 htT
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg := lift_v_nonneg_Icc hsol ht0 htT
  have hsignedInt : IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ (r - 1) *
        deriv (intervalDomainLift (u t)) x *
        deriv (intervalDomainLift (v t)) x *
        (1 + intervalDomainLift (v t) x) ^ (-beta)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact ((((hU.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul hdU).mul hdV).mul
      ((continuousOn_const.add hV).rpow_const (fun x hx => Or.inl
        (ne_of_gt (show 0 < 1 + intervalDomainLift (v t) x by
          linarith [hVnonneg x hx])))))
  apply intervalIntegral.integral_mono_on (by norm_num)
    hsignedInt
    (descentMixed_intervalIntegrable hsol ht0 htT)
  intro x hx
  have hUposx := lift_u_pos_Icc hsol ht0 htT x hx
  have hVnonnegx := lift_v_nonneg_Icc hsol ht0 htT x hx
  have hweight : 0 ≤
      intervalDomainLift (u t) x ^ (r - 1) *
        (1 + intervalDomainLift (v t) x) ^ (-beta) :=
    mul_nonneg (Real.rpow_nonneg hUposx.le _)
      (Real.rpow_nonneg (by linarith) _)
  calc
    intervalDomainLift (u t) x ^ (r - 1) *
          deriv (intervalDomainLift (u t)) x *
          deriv (intervalDomainLift (v t)) x *
          (1 + intervalDomainLift (v t) x) ^ (-beta) =
        (intervalDomainLift (u t) x ^ (r - 1) *
          (1 + intervalDomainLift (v t) x) ^ (-beta)) *
          (deriv (intervalDomainLift (u t)) x *
            deriv (intervalDomainLift (v t)) x) := by ring
    _ ≤ (intervalDomainLift (u t) x ^ (r - 1) *
          (1 + intervalDomainLift (v t) x) ^ (-beta)) *
          |deriv (intervalDomainLift (u t)) x *
            deriv (intervalDomainLift (v t)) x| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hweight
    _ = intervalDomainLift (u t) x ^ (r - 1) *
          |deriv (intervalDomainLift (u t)) x| *
          |deriv (intervalDomainLift (v t)) x| *
          (1 + intervalDomainLift (v t) x) ^ (-beta) := by
      rw [abs_mul]
      ring
/-- Increasing the positive denominator exponent decreases the weighted
gradient integral because `1 + v >= 1`. -/
theorem descentVGradient_antitone_eta
    {p : CM2Params} {T t r eta₁ eta₂ : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (heta : eta₁ ≤ eta₂) :
    descentVGradient r eta₂ u v t ≤ descentVGradient r eta₁ u v t := by
  unfold descentVGradient
  apply intervalIntegral.integral_mono_on (by norm_num)
    (descentVGradient_intervalIntegrable hsol ht0 htT)
    (descentVGradient_intervalIntegrable hsol ht0 htT)
  intro x hx
  have hUpos := lift_u_pos_Icc hsol ht0 htT x hx
  have hVnonneg := lift_v_nonneg_Icc hsol ht0 htT x hx
  have hbase : 1 ≤ 1 + intervalDomainLift (v t) x := by linarith
  have hexp : -eta₂ ≤ -eta₁ := by linarith
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hbase hexp)
    (mul_nonneg (Real.rpow_nonneg hUpos.le r) (sq_nonneg _))
/-- The lower-order signal moment in the arbitrary-weight elliptic identity is
bounded by the corresponding `u` moment when the weight exponent is at least
one. -/
theorem elliptic_weighted_signal_moment_le
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (heta : 1 ≤ eta) :
    (∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ r * intervalDomainLift (v t) x *
        (1 + intervalDomainLift (v t) x) ^ (-eta)) ≤
      ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ r := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    simpa [U] using solution_lift_pos_Icc hsol ht
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    simpa [V] using lift_v_nonneg_Icc hsol ht0 htT
  have hUint : IntervalIntegrable (fun x => U x ^ r) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (solution_lift_continuousOn_Icc hsol ht).rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
  have hleft : IntervalIntegrable
      (fun x => U x ^ r * V x * (1 + V x) ^ (-eta)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    have hVcont := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
    have hbase : ContinuousOn (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.add hVcont
    have hbasepow : ContinuousOn (fun x => (1 + V x) ^ (-eta))
        (Set.Icc (0 : ℝ) 1) :=
      hbase.rpow_const (fun x hx => Or.inl
        (ne_of_gt (show 0 < 1 + V x by linarith [hVnonneg x hx])))
    exact (((solution_lift_continuousOn_Icc hsol ht).rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul hVcont).mul hbasepow
  have htheta : Theta_beta (eta - 1) ≤ 1 :=
    Theta_beta_le_one (by linarith)
  calc
    (∫ x in (0 : ℝ)..1, U x ^ r * V x * (1 + V x) ^ (-eta)) ≤
        ∫ x in (0 : ℝ)..1, U x ^ r :=
      intervalIntegral.integral_mono_on (by norm_num) hleft hUint
        (fun x hx => by
          have hpow : 0 ≤ U x ^ r := Real.rpow_nonneg (hUpos x hx).le _
          have hv := theta_sub_one_bound heta (hVnonneg x hx)
          calc
            U x ^ r * V x * (1 + V x) ^ (-eta) =
                U x ^ r * (V x * (1 + V x) ^ (-eta)) := by ring
            _ ≤ U x ^ r * Theta_beta (eta - 1) :=
              mul_le_mul_of_nonneg_left hv hpow
            _ ≤ U x ^ r * 1 :=
              mul_le_mul_of_nonneg_left htheta hpow
            _ = U x ^ r := by ring)
    _ = _ := by rfl
end Chemotaxis.Paper2.IntervalDomainM
end
end

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM

theorem solution
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hbeta : 1 ≤ p.β) (hp : 1 < pExp) (hchi : 0 < p.χ₀) :
    let eta := 2 * p.β - 1
    let J := descentVGradient pExp (2 * p.β) u v t
    let G := ∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ (pExp - 2) *
        |deriv (intervalDomainLift (u t)) x| ^ 2
    let Y := ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ pExp
    ((pExp - 1) * p.χ₀ * eta / pExp -
        (pExp - 1) * p.χ₀ ^ 2 / 2) * J ≤
      (pExp - 1) / 2 * G +
        ((pExp - 1) * p.χ₀ * p.μ / pExp) * Y := by
  dsimp only
  let eta : ℝ := 2 * p.β - 1
  let J : ℝ := descentVGradient pExp (2 * p.β) u v t
  let G : ℝ := ∫ x in (0 : ℝ)..1,
    intervalDomainLift (u t) x ^ (pExp - 2) *
      |deriv (intervalDomainLift (u t)) x| ^ 2
  let Y : ℝ := ∫ x in (0 : ℝ)..1,
    intervalDomainLift (u t) x ^ pExp
  let S : ℝ := descentSignedMixed pExp eta u v t
  let A : ℝ := ∫ x in (0 : ℝ)..1,
    intervalDomainLift (u t) x ^ pExp * intervalDomainLift (v t) x *
      (1 + intervalDomainLift (v t) x) ^ (-eta)
  let B : ℝ := ∫ x in (0 : ℝ)..1,
    intervalDomainLift (u t) x ^ (pExp + p.γ) *
      (1 + intervalDomainLift (v t) x) ^ (-eta)
  let C : ℝ := p.χ₀ * (pExp - 1)
  let eps : ℝ := (pExp - 1) / 2
  have hp0 : 0 < pExp := lt_trans zero_lt_one hp
  have hp1 : 0 < pExp - 1 := sub_pos.mpr hp
  have heta : 1 ≤ eta := by dsimp [eta]; linarith
  have hC : 0 < C := mul_pos hchi hp1
  have heps : 0 < eps := div_pos hp1 (by norm_num)
  have hJnonneg : 0 ≤ J := by
    dsimp [J]
    exact descentVGradient_nonneg_of_solution hsol ht0 htT
  have hGnonneg : 0 ≤ G := by
    dsimp [G]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      mul_nonneg (Real.rpow_nonneg
        (lift_u_pos_Icc hsol ht0 htT x hx).le _) (sq_nonneg _))
  have hYnonneg : 0 ≤ Y := by
    dsimp [Y]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      Real.rpow_nonneg (lift_u_pos_Icc hsol ht0 htT x hx).le _)
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      mul_nonneg (Real.rpow_nonneg
        (lift_u_pos_Icc hsol ht0 htT x hx).le _)
        (Real.rpow_nonneg (by
          have hv := lift_v_nonneg_Icc hsol ht0 htT x hx
          linarith) _))
  have hid := elliptic_multiplier_ibp_identity_eta
    (p := p) (T := T) (t := t) (r := pExp) (eta := eta)
      (u := u) (v := v) hsol ht0 htT
  change eta * descentVGradient pExp (eta + 1) u v t =
      pExp * S + p.μ * A - p.ν * B at hid
  have hJid : descentVGradient pExp (eta + 1) u v t = J := by
    dsimp [eta, J]
    congr 2
    ring
  rw [hJid] at hid
  have hscaled :
      (C * eta / pExp) * J =
        C * S + (C * p.μ / pExp) * A -
          (C * p.ν / pExp) * B := by
    calc
      (C * eta / pExp) * J = (C / pExp) * (eta * J) := by ring
      _ = (C / pExp) * (pExp * S + p.μ * A - p.ν * B) := by rw [hid]
      _ = C * S + (C * p.μ / pExp) * A -
          (C * p.ν / pExp) * B := by
        field_simp [ne_of_gt hp0]
  have hdrop :
      (C * eta / pExp) * J ≤ C * S + (C * p.μ / pExp) * A := by
    have hcoef : 0 ≤ C * p.ν / pExp :=
      div_nonneg (mul_nonneg hC.le p.hν.le) hp0.le
    have := mul_nonneg hcoef hBnonneg
    linarith
  have hS : S ≤ descentMixed pExp eta u v t := by
    dsimp [S]
    exact descentSignedMixed_le_descentMixed hsol ht0 htT
  have hCS : C * S ≤ eps * G +
      (C ^ 2 / (4 * eps)) *
        descentVGradient pExp (2 * eta) u v t := by
    calc
      C * S ≤ C * descentMixed pExp eta u v t :=
        mul_le_mul_of_nonneg_left hS hC.le
      _ ≤ eps * G + (C ^ 2 / (4 * eps)) *
          descentVGradient (2 * pExp - pExp) (2 * eta) u v t := by
        simpa [G] using descentMixed_young_beta
          (p := p) (T := T) (t := t) (pExp := pExp) (r := pExp)
          (C := C) (eps := eps) (beta := eta) (u := u) (v := v)
          hsol ht0 htT heps
      _ = eps * G + (C ^ 2 / (4 * eps)) *
          descentVGradient pExp (2 * eta) u v t := by ring_nf
  have hJmono : descentVGradient pExp (2 * eta) u v t ≤ J := by
    dsimp [J, eta]
    apply descentVGradient_antitone_eta hsol ht0 htT
    linarith
  have hkNonneg : 0 ≤ C ^ 2 / (4 * eps) := by positivity
  have hCS' : C * S ≤ eps * G + (C ^ 2 / (4 * eps)) * J := by
    have hkmono := mul_le_mul_of_nonneg_left hJmono hkNonneg
    linarith
  have hA : A ≤ Y := by
    dsimp [A, Y]
    exact elliptic_weighted_signal_moment_le hsol ht0 htT heta
  have hAcoef : 0 ≤ C * p.μ / pExp :=
    div_nonneg (mul_nonneg hC.le p.hμ.le) hp0.le
  have hmain :
      (C * eta / pExp) * J ≤
        eps * G + (C ^ 2 / (4 * eps)) * J +
          (C * p.μ / pExp) * Y := by
    calc
      (C * eta / pExp) * J ≤ C * S + (C * p.μ / pExp) * A := hdrop
      _ ≤ (eps * G + (C ^ 2 / (4 * eps)) * J) +
          (C * p.μ / pExp) * Y :=
        add_le_add hCS' (mul_le_mul_of_nonneg_left hA hAcoef)
      _ = _ := by ring
  have hk : C ^ 2 / (4 * eps) = (pExp - 1) * p.χ₀ ^ 2 / 2 := by
    dsimp [C, eps]
    field_simp [ne_of_gt hp1]
    ring
  dsimp [C, eps, eta, J, G, Y] at hmain ⊢
  rw [hk] at hmain
  ring_nf at hmain ⊢
  linarith
