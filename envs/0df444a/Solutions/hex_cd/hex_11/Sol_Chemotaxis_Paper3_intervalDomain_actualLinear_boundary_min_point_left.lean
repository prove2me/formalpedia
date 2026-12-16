-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomain_actualLinear_boundary_min_point_left
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:11:42.854763+00:00
-- url     : https://prove2.me/submissions/1385e564-8107-492d-8223-d740f540fbaa

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_2a.hex_b0.Def_Chemotaxis_Paper2_IntervalDomainFluxIntegrandDeriv
import Definitions.hex_46.hex_9a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceActualLinearMinPoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

set_option maxSynthPendingDepth 3

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- **Boundary (left) second-derivative test.**  A right-boundary minimum with
vanishing Neumann right-limit forces a nonnegative `w''` right-limit. -/
theorem boundary_min_deriv2_rlimit_nonneg
    {w : ℝ → ℝ} {η V : ℝ} (hη : 0 < η)
    (hwcont : ContinuousWithinAt w (Set.Ici 0) 0)
    (hmin : ∀ x ∈ Set.Ioo (0 : ℝ) η, w 0 ≤ w x)
    (hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt w (deriv w x) x)
    (hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt (deriv w) (deriv (deriv w) x) x)
    (hw'lim : Tendsto (deriv w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hw''lim : Tendsto (deriv (deriv w)) (nhdsWithin 0 (Set.Ioi 0)) (nhds V)) :
    0 ≤ V := by
  by_contra hV
  push Not at hV
  -- A right-neighbourhood `(0,δ)` where `w'' < V/2 < 0`.
  have hVhalf : V / 2 < 0 := by linarith
  have hev : ∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), deriv (deriv w) x < V / 2 :=
    hw''lim.eventually_lt_const (by linarith)
  obtain ⟨δ, hδ_mem, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Filter.inter_mem hev (Ioo_mem_nhdsGT hη))
  have hδ_pos : 0 < δ := hδ_mem
  have hw''neg : ∀ x ∈ Set.Ioo (0:ℝ) δ, deriv (deriv w) x < 0 := fun x hx =>
    lt_trans (hδ_sub hx).1 hVhalf
  have hsubη : Set.Ioo (0:ℝ) δ ⊆ Set.Ioo (0:ℝ) η := fun x hx => (hδ_sub hx).2
  -- `w'` is antitone on `(0,δ)` (`w'' ≤ 0`).
  have hw'_anti : AntitoneOn (deriv w) (Set.Ioo (0:ℝ) δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun x hx => ((hd2 x (hsubη hx)).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hd2 x (hsubη hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hd2 x (hsubη hx)).deriv]
      exact (hw''neg x hx).le
  -- Hence `w' ≤ 0` on `(0,δ)` (antitone with right-limit `0`).
  have hw'_nonpos : ∀ x ∈ Set.Ioo (0:ℝ) δ, deriv w x ≤ 0 := by
    intro x hx
    refine ge_of_tendsto hw'lim ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hw'_anti ⟨hy.1, lt_trans hy.2 hx.2⟩ hx (le_of_lt hy.2)
  -- Hence `w` is antitone on `(0,δ)`.
  have hw_anti : AntitoneOn w (Set.Ioo (0:ℝ) δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun x hx => ((hd1 x (hsubη hx)).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hd1 x (hsubη hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact hw'_nonpos x hx
  -- `w(x) ≤ w(0)` (antitone with right-limit `w(0)`); with `hmin`, `w(x)=w(0)`.
  have hw_le : ∀ x ∈ Set.Ioo (0:ℝ) δ, w x ≤ w 0 := by
    intro x hx
    have hcont0 : Tendsto w (nhdsWithin 0 (Set.Ioi 0)) (nhds (w 0)) :=
      hwcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    refine ge_of_tendsto hcont0 ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hw_anti ⟨hy.1, lt_trans hy.2 hx.2⟩ hx (le_of_lt hy.2)
  have hw_const : ∀ x ∈ Set.Ioo (0:ℝ) δ, w x = w 0 := fun x hx =>
    le_antisymm (hw_le x hx) (hmin x (hsubη hx))
  -- `w ≡ w 0` on the open `(0,δ)` ⇒ `w'' = 0` there ⇒ contradiction.
  set x₀ : ℝ := δ / 2 with hx₀_def
  have hx₀_mem : x₀ ∈ Set.Ioo (0:ℝ) δ := ⟨by positivity, by simp only [hx₀_def]; linarith⟩
  have hev_const : w =ᶠ[nhds x₀] (fun _ => w 0) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx₀_mem)
      (fun y hy => hw_const y hy)
  have hderiv0 : deriv w =ᶠ[nhds x₀] (fun _ => (0:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_mem] with y hy
    have : w =ᶠ[nhds y] (fun _ => w 0) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy)
        (fun z hz => hw_const z hz)
    rw [this.deriv_eq]; exact deriv_const y (w 0)
  have hd2_zero : deriv (deriv w) x₀ = 0 := by
    rw [hderiv0.deriv_eq]; exact deriv_const x₀ 0
  exact absurd hd2_zero (ne_of_lt (hw''neg x₀ hx₀_mem))
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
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
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
theorem theta_linear_bound_public {p : CM2Params} {V : ℝ}
    (hβ : 1 ≤ p.β) (hV : 0 ≤ V) :
    V / (1 + V) ^ p.β ≤ Theta_beta (p.β - 1) := by
  have hb_nonneg : 0 ≤ p.β - 1 := by linarith
  rcases lt_or_eq_of_le hb_nonneg with hbpos | hbzero
  · by_cases hV0 : V = 0
    · subst hV0
      simp [Theta_beta_nonneg hb_nonneg]
    · have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
      have h := Lemma_2_5_normalized_Theta_bound
        (beta := p.β - 1) hbpos (v := V) hVpos
      simpa [show 1 + (p.β - 1) = p.β by ring] using h
  · have hpβ : p.β = 1 := by linarith
    rw [hpβ, show (1 : ℝ) - 1 = 0 by ring, Theta_beta_zero]
    have hpos : 0 < 1 + V := by linarith
    rw [Real.rpow_one, div_le_iff₀ hpos]
    linarith
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Chemotaxis.MinPersistenceAtoms
open Set Filter Topology
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hminlift : ∀ y ∈ Set.Ioo (0 : ℝ) 1, intervalDomainLift (u t) 0 ≤ intervalDomainLift (u t) y) :
    actualLinearLogisticRhs p (intervalDomainLift (u t) 0) ≤
      deriv (fun r => intervalDomainLift (u r) 0) t := by
  have htmem : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨hC2, _, _, hNeu, hClosed, hJDt, _⟩ := hsol.regularity
  set U : ℝ → ℝ := intervalDomainLift (u t) with hU_def
  set Vv : ℝ → ℝ := intervalDomainLift (v t) with hVv_def
  have hu_c2 : ContDiffOn ℝ 2 U (Set.Ioo (0 : ℝ) 1) := (hC2 t htmem).1
  have hv_c2 : ContDiffOn ℝ 2 Vv (Set.Ioo (0 : ℝ) 1) := (hC2 t htmem).2
  have hu_cont_Icc : ContinuousOn U (Set.Icc (0 : ℝ) 1) := (hClosed t htmem).1.1.continuousOn
  have hv_cont_Icc : ContinuousOn Vv (Set.Icc (0 : ℝ) 1) := (hClosed t htmem).2.1.continuousOn
  have hNeuU0 : Tendsto (deriv U) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := (hNeu t htmem).1.1
  have hNeuV0 : Tendsto (deriv Vv) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := (hNeu t htmem).2.1
  have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h01 : (0 : ℝ) < 1 := by norm_num
  have hU0_pos : 0 < U 0 := by
    rw [hU_def, intervalDomainLift, dif_pos h0Icc]
    exact hsol.u_pos_prime ht0 htT
  have hv_nn : ∀ y, 0 ≤ Vv y := by
    intro y; rw [hVv_def]; unfold intervalDomainLift
    split_ifs with hy <;> first | exact hsol.v_nonneg ht0 htT | exact le_refl 0
  have hpos_v : ∀ y, (0 : ℝ) < 1 + Vv y := fun y => by linarith [hv_nn y]
  set G : ℝ → ℝ := fun x => deriv (fun r => intervalDomainLift (u r) x) t with hG_def
  set R : ℝ → ℝ := fun x => U x * (p.a - p.b * (U x) ^ p.α) with hR_def
  set Cfun : ℝ → ℝ := fun x => deriv (fun y => U y * deriv Vv y / (1 + Vv y) ^ p.β) x with hCfun_def
  have hfilter : nhdsWithin (0 : ℝ) (Set.Ioo 0 1)
    = nhdsWithin 0 (Set.Ioi 0) := nhdsWithin_Ioo_eq_nhdsGT h01
  have hG_lim : Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 0)) := by
    have hmaps : Set.MapsTo (fun w => (t, w)) (Set.Icc (0 : ℝ) 1) (Set.Ioo (0 : ℝ) T
      ×ˢ Set.Icc (0 : ℝ) 1) := fun w hw => ⟨htmem, hw⟩
    have hcomp : ContinuousOn G (Set.Icc (0 : ℝ) 1) := hJDt.1.comp (Continuous.continuousOn
      (by fun_prop : Continuous fun w : ℝ => (t, w))) hmaps
    rw [← hfilter]; exact (hcomp 0 h0Icc).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have hR_lim : Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds (R 0)) := by
    have hRcontOn : ContinuousOn R (Set.Icc (0 : ℝ) 1) := hu_cont_Icc.mul (continuousOn_const.sub
      (continuousOn_const.mul (hu_cont_Icc.rpow_const (fun x _ => Or.inr p.hα.le))))
    rw [← hfilter]; exact (hRcontOn 0 h0Icc).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have hUxx_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv U) x = G x - R x + p.χ₀ * Cfun x := by
    intro x hx
    have hmem : (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint)
      ∈ intervalDomain.inside := hx
    have hpu := hsol.pde_u ht0 htT hmem
    have e_td : intervalDomain.timeDeriv u t ⟨x, Set.Ioo_subset_Icc_self hx⟩ = G x := by
      change deriv (fun r => u r ⟨x, Set.Ioo_subset_Icc_self hx⟩) t = G x
      simp only [hG_def]
      congr 1
      funext r
      rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hx)]
    have e_lap : intervalDomain.laplacian (u t) ⟨x, Set.Ioo_subset_Icc_self hx⟩
      = deriv (deriv U) x := rfl
    have e_cd : intervalDomain.chemotaxisDiv p (u t) (v t) ⟨x, Set.Ioo_subset_Icc_self hx⟩
      = Cfun x := rfl
    have e_u : u t (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) = U x := by
      rw [hU_def, intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hx)]
    rw [e_td, e_lap, e_cd, e_u] at hpu; rw [hR_def]; linarith [hpu]
  have hPDE_v : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv Vv) y = p.μ * Vv y - p.ν * (U y) ^ p.γ := by
    intro y hy
    have hxy : (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) ∈ intervalDomain.inside := hy
    have hpv := hsol.pde_v ht0 htT hxy
    have e_lap : intervalDomain.laplacian (v t) ⟨y, Set.Ioo_subset_Icc_self hy⟩
      = deriv (deriv Vv) y := rfl
    have e_u : u t (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) = U y := by
      rw [hU_def, intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
    have e_v : v t (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) = Vv y := by
      rw [hVv_def, intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
    rw [e_lap, e_u, e_v] at hpv; linarith [hpv]
  set CL : ℝ := 0 * (0 * (1 + Vv 0) ^ (-p.β)) + U 0 * (-p.β * (1 + Vv 0) ^ (-p.β - 1) * (0 : ℝ) ^ 2
    + (1 + Vv 0) ^ (-p.β) * (p.μ * Vv 0 - p.ν * (U 0) ^ p.γ)) with hCL_def
  have hCexpr : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Cfun x = deriv U x * (deriv Vv x * (1 + Vv x) ^ (-p.β))
    + U x * (-p.β * (1 + Vv x) ^ (-p.β - 1) * (deriv Vv x) ^ 2 + (1 + Vv x) ^ (-p.β) * (p.μ * Vv x
    - p.ν * (U x) ^ p.γ)) := by
    intro x hx
    have hUx : HasDerivAt U (deriv U x) x := (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hx).1
    have hVx : HasDerivAt Vv (deriv Vv x) x :=
      (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hx).1
    have hVxx : HasDerivAt (deriv Vv) (deriv (deriv Vv) x) x :=
      (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hx).2
    have hP' : HasDerivAt (fun y => deriv Vv y * (1 + Vv y) ^ (-p.β)) (-p.β * (1 + Vv x) ^ (-p.β
      - 1) * (deriv Vv x) ^ 2 + (1 + Vv x) ^ (-p.β)
      * (deriv (deriv Vv) x)) x := flux_integrand_hasDerivAt hVx hVxx (hpos_v x)
    have hFeq2 : (fun y => U y * deriv Vv y / (1 + Vv y) ^ p.β) = (fun y =>
      U y * (deriv Vv y * (1 + Vv y) ^ (-p.β))) := by
      funext y
      rw [mul_div_assoc, Real.rpow_neg (hpos_v y).le, div_eq_mul_inv]
    have hCfx : Cfun x = deriv U x * (deriv Vv x * (1 + Vv x) ^ (-p.β)) + U x * (-p.β * (1 + Vv x)
      ^ (-p.β - 1) * (deriv Vv x) ^ 2 + (1 + Vv x) ^ (-p.β) * (deriv (deriv Vv) x)) := by
      simp only [hCfun_def]
      rw [hFeq2]
      exact (hUx.mul hP').deriv
    rw [hCfx, hPDE_v x hx]
  have hU0L : Tendsto U (nhdsWithin 0 (Set.Ioi 0)) (nhds (U 0)) := by
    have h := (hu_cont_Icc 0 h0Icc).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    rwa [hfilter] at h
  have hVv0L : Tendsto Vv (nhdsWithin 0 (Set.Ioi 0)) (nhds (Vv 0)) := by
    have h := (hv_cont_Icc 0 h0Icc).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    rwa [hfilter] at h
  have h1Vv0L : Tendsto (fun x => 1 + Vv x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1
    + Vv 0)) := hVv0L.const_add 1
  have hrpb : Tendsto (fun x => (1 + Vv x) ^ (-p.β)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 + Vv 0)
    ^ (-p.β))) := h1Vv0L.rpow_const (Or.inl (ne_of_gt (hpos_v 0)))
  have hrpb1 : Tendsto (fun x => (1 + Vv x) ^ (-p.β - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1
    + Vv 0) ^ (-p.β - 1))) := h1Vv0L.rpow_const (Or.inl (ne_of_gt (hpos_v 0)))
  have hUg : Tendsto (fun x => (U x) ^ p.γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((U 0)
    ^ p.γ)) := hU0L.rpow_const (Or.inl (ne_of_gt hU0_pos))
  have hexpr : Tendsto (fun x => deriv U x * (deriv Vv x * (1 + Vv x) ^ (-p.β)) + U x * (-p.β * (1
    + Vv x) ^ (-p.β - 1) * (deriv Vv x) ^ 2 + (1 + Vv x) ^ (-p.β) * (p.μ * Vv x - p.ν * (U x)
    ^ p.γ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds CL) := by
    have hsum := (hNeuU0.mul (hNeuV0.mul hrpb)).add (hU0L.mul ((((tendsto_const_nhds (x
      := -p.β)).mul hrpb1).mul (hNeuV0.pow 2)).add (hrpb.mul ((hVv0L.const_mul p.μ).sub
      (hUg.const_mul p.ν)))))
    rw [hCL_def]; exact hsum
  have hC_lim : Tendsto Cfun (nhdsWithin 0 (Set.Ioi 0)) (nhds CL) := by
    refine hexpr.congr' ?_
    rw [← hfilter]
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hCexpr x hx).symm
  have hCL_le : CL ≤ U 0 * (p.μ * Theta_beta (p.β - 1)) := by
    have hden_nonneg : 0 ≤ (1 + Vv 0) ^ (-p.β) := Real.rpow_nonneg
      (by linarith [hv_nn 0] : 0 ≤ 1 + Vv 0) _
    have hUγ_nonneg : 0 ≤ (U 0) ^ p.γ := Real.rpow_nonneg hU0_pos.le _
    have hdrop : (1 + Vv 0) ^ (-p.β) * (p.μ * Vv 0 - p.ν * (U 0) ^ p.γ) ≤ (1 + Vv 0) ^ (-p.β) * (p.μ
      * Vv 0) := mul_le_mul_of_nonneg_left
      (by have : 0 ≤ p.ν * (U 0) ^ p.γ := mul_nonneg p.hν.le hUγ_nonneg; linarith) hden_nonneg
    have hpow_eq : (1 + Vv 0) ^ (-p.β) * (p.μ * Vv 0) = p.μ * (Vv 0 / (1 + Vv 0) ^ p.β) := by
      rw [Real.rpow_neg (le_of_lt (by linarith [hv_nn 0] : 0 < 1 + Vv 0))]
      ring
    have hsecond : (1 + Vv 0) ^ (-p.β) * (p.μ * Vv 0 - p.ν * (U 0) ^ p.γ) ≤ p.μ * Theta_beta (p.β
      - 1) := by
      exact hdrop.trans (by
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_left
          (theta_linear_bound_public (p := p) hβ (hv_nn 0)) p.hμ.le)
    rw [hCL_def]; norm_num; exact mul_le_mul_of_nonneg_left hsecond hU0_pos.le
  set Vlim : ℝ := G 0 - R 0 + p.χ₀ * CL with hVlim_def
  have hUxx_lim : Tendsto (deriv (deriv U)) (nhdsWithin 0 (Set.Ioi 0)) (nhds Vlim) := by
    refine ((hG_lim.sub hR_lim).add (hC_lim.const_mul p.χ₀)).congr' ?_
    rw [← hfilter]
    filter_upwards [self_mem_nhdsWithin] with x hx using (hUxx_eq x hx).symm
  have hwcont : ContinuousWithinAt U (Set.Ici 0) 0 := by
    refine (hu_cont_Icc 0 h0Icc).mono_of_mem_nhdsWithin ?_
    have hIcc_eq : Set.Icc (0 : ℝ) 1 = Set.Ici (0 : ℝ) ∩ Set.Iic 1 := by
      ext z
      simp [Set.mem_Icc, Set.mem_Ici, Set.mem_Iic]
    rw [hIcc_eq]
    exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h01))
  have hd1U : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt U (deriv U x) x := fun x hx =>
    (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hx).1
  have hd2U : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv U) (deriv (deriv U) x) x := fun x hx =>
    (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hx).2
  have hVlim_nonneg : 0 ≤ Vlim := boundary_min_deriv2_rlimit_nonneg h01 hwcont (fun x hx =>
    hminlift x hx) hd1U hd2U hNeuU0 hUxx_lim
  have hG0 : G 0 = Vlim + R 0 - p.χ₀ * CL := by rw [hVlim_def]; ring
  have hchem : -p.χ₀ * (U 0 * (p.μ * Theta_beta (p.β - 1))) ≤ -p.χ₀
    * CL := mul_le_mul_of_nonpos_left hCL_le (by linarith : -p.χ₀ ≤ 0)
  have hpow : U 0 * (p.b * (U 0) ^ p.α) = p.b * (U 0) ^ (1 + p.α) := by
    rw [Real.rpow_add_of_nonneg hU0_pos.le (by norm_num : 0 ≤ (1 : ℝ)) p.hα.le, Real.rpow_one]
    ring
  rw [show deriv (fun r => intervalDomainLift (u r) 0) t = G 0 from rfl, hG0]
  simp only [actualLinearLogisticRhs, actualLinearChemLoss, hR_def]
  nlinarith [hVlim_nonneg, hchem, hpow]
