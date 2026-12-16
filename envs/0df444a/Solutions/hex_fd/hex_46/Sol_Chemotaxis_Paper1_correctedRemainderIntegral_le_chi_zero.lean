-- Prove2me | solution 1 for Chemotaxis.Paper1.correctedRemainderIntegral_le_chi_zero
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:47:23.083219+00:00
-- url     : https://prove2.me/submissions/bb542c95-60fa-4b29-8737-c85076fc93b7

import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_Theorem12WeightedFiniteness
import Definitions.hex_cc.hex_41.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingTrajectory
import Definitions.hex_ab.hex_b3.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityLinearSource
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
theorem continuous_reactionFun {a : ℝ} (ha : 0 ≤ a) :
    Continuous (reactionFun a) := by
  unfold reactionFun
  exact continuous_id.mul (continuous_const.sub
    (Real.continuous_rpow_const ha))
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
theorem meanCoefficient_mul_sub (beta s r : ℝ) :
    meanCoefficient beta s r * (s - r) = s ^ beta - r ^ beta := by
  by_cases hsr : s = r
  · simp [meanCoefficient, hsr]
  · rw [meanCoefficient, if_neg hsr, div_mul_cancel₀]
    exact sub_ne_zero.mpr hsr
theorem meanA_mul_sub
    (beta : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t x : ℝ) :
    meanA beta u U t x * (u t x - U x) =
      (u t x) ^ beta - (U x) ^ beta :=
  meanCoefficient_mul_sub beta (u t x) (U x)
theorem chemFluxDifference_expansion_corrected
    (p : CMParams) (u v : ℝ → ℝ → ℝ) (U V : ℝ → ℝ)
    (t x : ℝ) (hu : 0 ≤ u t x) (hU : 0 ≤ U x) :
    (p.m * (u t x) ^ (p.m - 1) * deriv (u t) x * deriv (v t) x +
          (u t x) ^ p.m * (v t x - (u t x) ^ p.γ)) -
        (p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
          (U x) ^ p.m * (V x - (U x) ^ p.γ)) =
      fluxB1 p u v t x * (deriv (u t) x - deriv U x) +
        (fluxB2 p u v U t x +
            v t x * meanA p.m u U t x -
              meanA (p.m + p.γ) u U t x) * (u t x - U x) +
        fluxB3 p U x * (deriv (v t) x - deriv V x) +
        fluxB4 p U x * (v t x - V x) := by
  have hm1 := meanA_mul_sub (p.m - 1) u U t x
  have hm := meanA_mul_sub p.m u U t x
  have hmg := meanA_mul_sub (p.m + p.γ) u U t x
  have hupow : (u t x) ^ p.m * (u t x) ^ p.γ =
      (u t x) ^ (p.m + p.γ) :=
    (Real.rpow_add_of_nonneg hu
      (le_trans zero_le_one p.hm) (le_trans zero_le_one p.hγ)).symm
  have hUpow : (U x) ^ p.m * (U x) ^ p.γ =
      (U x) ^ (p.m + p.γ) :=
    (Real.rpow_add_of_nonneg hU
      (le_trans zero_le_one p.hm) (le_trans zero_le_one p.hγ)).symm
  unfold fluxB1 fluxB2 fluxB3 fluxB4
  linear_combination
    -(p.m * deriv (v t) x * deriv U x) * hm1 -
      v t x * hm + hmg - hupow + hUpow
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Product differentiation plus the elliptic equation realizes the
chemotactic flux derivative.  The `C¹/C²` assumptions are explicit because
the minimal `IsClassicalSolution` structure records only first spatial
differentiability. -/
theorem fluxDerivative_realization
    (p : CMParams) {f g : ℝ → ℝ} {x : ℝ}
    (hf1 : ContDiff ℝ 1 f) (hg2 : ContDiff ℝ 2 g)
    (hell : iteratedDeriv 2 g x - g x + (f x) ^ p.γ = 0) :
    deriv (fun y => (f y) ^ p.m * deriv g y) x =
      p.m * (f x) ^ (p.m - 1) * deriv f x * deriv g x +
        (f x) ^ p.m * (g x - (f x) ^ p.γ) := by
  have hf_diff : Differentiable ℝ f :=
    (contDiff_one_iff_deriv.mp hf1).1
  have hg2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g := by
    have hsimpa := hg2
    exact hsimpa
  have hgd1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp hg2').2.2
  have hgd_diff : Differentiable ℝ (deriv g) :=
    (contDiff_one_iff_deriv.mp hgd1).1
  have hpow :
      HasDerivAt (fun y => (f y) ^ p.m)
        (deriv f x * p.m * (f x) ^ (p.m - 1)) x :=
    (hf_diff x).hasDerivAt.rpow_const (Or.inr p.hm)
  have hprod := hpow.mul (hgd_diff x).hasDerivAt
  have hiter : iteratedDeriv 2 g x = deriv (deriv g) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hsecond : deriv (deriv g) x = g x - (f x) ^ p.γ := by
    rw [hiter] at hell
    linarith
  have hfun :
      (fun y => (f y) ^ p.m * deriv g y) =
        (fun y => (f y) ^ p.m) * deriv g := by
    funext y
    rfl
  rw [hfun, hprod.deriv, hsecond]
  ring
/-- The dynamic co-moving flux realization supplied by classical elliptic
regularity at a fixed positive time. -/
theorem coMovingFluxDerivative_realization_of_classical
    (p : CMParams) {T c t x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t)) :
    deriv
        (fun y => (coMovingPath c u t y) ^ p.m *
          deriv (coMovingPath c v t) y) x =
      p.m * (coMovingPath c u t x) ^ (p.m - 1) *
          deriv (coMovingPath c u t) x * deriv (coMovingPath c v t) x +
        (coMovingPath c u t x) ^ p.m *
          (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ) := by
  apply fluxDerivative_realization p hu1 hv2
  exact (hsol.shift_space (c * t)).pde_v t x ht0 htT
/-- The traveling-wave flux realization supplied by profile `C¹/C²`
regularity. -/
theorem waveFluxDerivative_realization
    (p : CMParams) {c x : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    deriv (fun y => (U y) ^ p.m * deriv V y) x =
      p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
        (U x) ^ p.m * (V x - (U x) ^ p.γ) :=
  fluxDerivative_realization p hU1 hV2 (hTW.ode_V x)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Two square-integrable continuous real fields have an integrable product.
This is the whole-line Young inequality in the exact form needed for the
energy boundary terms. -/
theorem integrable_mul_of_sq_integrable_of_continuous
    {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun x => (f x) ^ 2))
    (hg2 : Integrable (fun x => (g x) ^ 2)) :
    Integrable (fun x => f x * g x) := by
  let dom : ℝ → ℝ := fun x =>
    (1 / 2 : ℝ) * (f x) ^ 2 + (1 / 2 : ℝ) * (g x) ^ 2
  have hdom : Integrable dom := by
    dsimp [dom]
    exact (hf2.const_mul (1 / 2 : ℝ)).add
      (hg2.const_mul (1 / 2 : ℝ))
  refine Integrable.mono' hdom (hf.mul hg).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  have hyoung := two_mul_le_add_sq |f x| |g x|
  rw [sq_abs, sq_abs] at hyoung
  dsimp [dom]
  rw [abs_mul]
  nlinarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact exponential conjugation of the corrected flux-derivative identity.
The two derivative realizations are supplied by the classical PDE and the
traveling-wave elliptic equation. -/
theorem weightedFluxDerivativeExpanded_eq
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x) (hU : 0 ≤ U x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    Real.exp (eta * x) *
        (deriv
            (fun y => (coMovingPath c u t y) ^ p.m *
              deriv (coMovingPath c v t) y) x -
          deriv (fun y => (U y) ^ p.m * deriv V y) x) =
      weightedFluxDerivativeExpanded p eta
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U t)
        (weightedPopulationX eta (coMovingPath c u) U t)
        (weightedSignal eta (coMovingPath c v) V t)
        (weightedSignalX eta (coMovingPath c v) V t) t x := by
  rw [coMovingFluxDerivative_realization_of_classical
      p hsol ht0 htT hu1 hv2,
    waveFluxDerivative_realization p hTW hU1 hV2,
    chemFluxDifference_expansion_corrected p
      (coMovingPath c u) (coMovingPath c v) U V t x hu hU]
  unfold weightedFluxDerivativeExpanded
  unfold weightedPopulationX weightedPopulation
  unfold weightedSignalX weightedSignal
  unfold correctedChemZeroCoefficient
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- The four-term lower-order source, after removal of the zero-order growth
already contained in `weightedMovingHeatEta`, is exactly the physical
chemotaxis-plus-reaction forcing. -/
theorem weightedLowerOrderSource_sub_growth_eq_generatorForcing
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x) (hU : 0 ≤ U x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    weightedLowerOrderSource p eta c
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U t)
        (weightedPopulationX eta (coMovingPath c u) U t)
        (weightedSignal eta (coMovingPath c v) V t)
        (weightedSignalX eta (coMovingPath c v) V t) t x -
      (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x =
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V t x := by
  have hflux := weightedFluxDerivativeExpanded_eq
    p (eta := eta) (t := t) (x := x)
    hsol ht0 htT hTW hu hU hu1 hv2 hU1 hV2
  have hpow_u : coMovingPath c u t x *
      (coMovingPath c u t x) ^ p.α =
      (coMovingPath c u t x) ^ (1 + p.α) := by
    rw [Real.rpow_add_of_nonneg hu zero_le_one
      (zero_le_one.trans p.hα), Real.rpow_one]
  have hpow_U : U x * (U x) ^ p.α = (U x) ^ (1 + p.α) := by
    rw [Real.rpow_add_of_nonneg hU zero_le_one
      (zero_le_one.trans p.hα), Real.rpow_one]
  have hreact :
      reactionFun p.α (coMovingPath c u t x) -
          reactionFun p.α (U x) =
        (1 - meanA (1 + p.α) (coMovingPath c u) U t x) *
          (coMovingPath c u t x - U x) := by
    have hA := meanA_mul_sub
      (1 + p.α) (coMovingPath c u) U t x
    unfold reactionFun
    rw [show coMovingPath c u t x *
          (1 - coMovingPath c u t x ^ p.α) =
        coMovingPath c u t x -
          coMovingPath c u t x * coMovingPath c u t x ^ p.α by ring,
      show U x * (1 - U x ^ p.α) =
        U x - U x * U x ^ p.α by ring,
      hpow_u, hpow_U]
    ring_nf at hA ⊢
    linarith
  unfold weightedLowerOrderSource correctedJ2Coefficient
    weightedGeneratorForcing weightedPopulation
  rw [show Real.exp (eta * x) *
        (-p.χ *
            (deriv
                (fun y => coMovingPath c u t y ^ p.m *
                  deriv (coMovingPath c v t) y) x -
              deriv (fun y => U y ^ p.m * deriv V y) x) +
          (reactionFun p.α (coMovingPath c u t x) -
            reactionFun p.α (U x))) =
      -p.χ * (Real.exp (eta * x) *
        (deriv
            (fun y => coMovingPath c u t y ^ p.m *
              deriv (coMovingPath c v t) y) x -
          deriv (fun y => U y ^ p.m * deriv V y) x)) +
        Real.exp (eta * x) *
          (reactionFun p.α (coMovingPath c u t x) -
            reactionFun p.α (U x)) by ring,
      hflux]
  unfold weightedFluxDerivativeExpanded
    weightedPopulationX weightedPopulation
    weightedSignalX weightedSignal
  rw [hreact]
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
 theorem weighted_raw_difference_sq_integrable
    {eta : ℝ} {u₂ u₁ : ℝ → ℝ}
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x =>
      (Real.exp (eta * x) * (u₂ x - u₁ x)) ^ 2) := by
  refine hclose.congr (Eventually.of_forall fun x => ?_)
  change Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2 =
    (Real.exp (eta * x) * (u₂ x - u₁ x)) ^ 2
  symm
  rw [mul_pow, sq_abs, show Real.exp (eta * x) ^ 2 =
      Real.exp (2 * eta * x) by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring]
 theorem weighted_raw_difference_sq_integral_eq
    {eta : ℝ} {u₂ u₁ : ℝ → ℝ} :
    (∫ x : ℝ, (Real.exp (eta * x) * (u₂ x - u₁ x)) ^ 2) =
      ∫ x : ℝ, Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2 := by
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (Real.exp (eta * x) * (u₂ x - u₁ x)) ^ 2 =
      Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2
    rw [mul_pow, sq_abs, show Real.exp (eta * x) ^ 2 =
        Real.exp (2 * eta * x) by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring]
/-- Operator bound 6.  The reaction difference is a bounded multiplication
operator on the weighted space. -/
theorem weighted_reaction_difference_L2eta_bounded
    (p : CMParams) {M eta : ℝ} (hM : 0 ≤ M)
    {u₂ u₁ : ℝ → ℝ}
    (hu₂ : IsCUnifBdd u₂) (hu₁ : IsCUnifBdd u₁)
    (hu₂_mem : ∀ x, u₂ x ∈ Set.Icc (0 : ℝ) M)
    (hu₁_mem : ∀ x, u₁ x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2)) :
    Integrable
        (fun x => weightedReactionDifference p eta u₂ u₁ x ^ 2) ∧
      (∫ x : ℝ, weightedReactionDifference p eta u₂ u₁ x ^ 2) ≤
        reactionLip p.α M ^ 2 *
          ∫ x : ℝ,
            Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2 := by
  let q : ℝ → ℝ := fun x =>
    Real.exp (eta * x) * (u₂ x - u₁ x)
  have hq : Integrable (fun x => q x ^ 2) := by
    simpa [q] using weighted_raw_difference_sq_integrable hclose
  have hL0 := reactionLip_nonneg p.hα hM
  have hpoint : ∀ x,
      |weightedReactionDifference p eta u₂ u₁ x| ≤
        reactionLip p.α M * |q x| := by
    intro x
    have hr := reaction_increment_abs_le p.hα hM
      (hu₁_mem x) (hu₂_mem x)
    unfold weightedReactionDifference
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    dsimp [q]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (eta * x) *
          |reactionFun p.α (u₂ x) - reactionFun p.α (u₁ x)| ≤
          Real.exp (eta * x) *
            (reactionLip p.α M * |u₂ x - u₁ x|) :=
        mul_le_mul_of_nonneg_left hr (Real.exp_nonneg _)
      _ = reactionLip p.α M *
          (Real.exp (eta * x) * |u₂ x - u₁ x|) := by ring
  have hpoint_sq : ∀ x,
      weightedReactionDifference p eta u₂ u₁ x ^ 2 ≤
        reactionLip p.α M ^ 2 * q x ^ 2 := by
    intro x
    have hs := (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg hL0 (abs_nonneg _))).2 (hpoint x)
    simpa [sq_abs, mul_pow] using hs
  have hdom : Integrable (fun x =>
      reactionLip p.α M ^ 2 * q x ^ 2) :=
    hq.const_mul _
  have hout_meas : AEStronglyMeasurable
      (fun x => weightedReactionDifference p eta u₂ u₁ x ^ 2) := by
    have hr₂ : Continuous (fun x => reactionFun p.α (u₂ x)) :=
      (continuous_reactionFun
        (le_trans zero_le_one p.hα)).comp hu₂.1
    have hr₁ : Continuous (fun x => reactionFun p.α (u₁ x)) :=
      (continuous_reactionFun
        (le_trans zero_le_one p.hα)).comp hu₁.1
    have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) := by
      fun_prop
    exact ((hexp.mul (hr₂.sub hr₁)).pow 2).aestronglyMeasurable
  have hout : Integrable
      (fun x => weightedReactionDifference p eta u₂ u₁ x ^ 2) := by
    refine Integrable.mono' hdom hout_meas ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint_sq x
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, weightedReactionDifference p eta u₂ u₁ x ^ 2) ≤
        ∫ x : ℝ, reactionLip p.α M ^ 2 * q x ^ 2 :=
      integral_mono hout hdom hpoint_sq
    _ = reactionLip p.α M ^ 2 * ∫ x : ℝ, q x ^ 2 := by
      rw [integral_const_mul]
    _ = reactionLip p.α M ^ 2 *
        ∫ x : ℝ,
          Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2 := by
      rw [weighted_raw_difference_sq_integral_eq]
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The weighted closeness integral is exactly the square integral of the
formal weighted population perturbation. -/
theorem weightedPopulation_sq_integrable_of_weighted_difference
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u t x - U x| ^ 2)) :
    Integrable (fun x =>
      (weightedPopulation eta u U t x) ^ 2) := by
  refine hclose.congr (Eventually.of_forall fun x => ?_)
  change Real.exp (2 * eta * x) * |u t x - U x| ^ 2 =
    (Real.exp (eta * x) * (u t x - U x)) ^ 2
  rw [mul_pow, sq_abs]
  congr 1
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The genuine weighted generator forcing is a continuous spatial function
on every classical `C²` slice.  The proof uses the physical product-rule
representative, so no continuity of a formal `deriv` is assumed. -/
theorem weightedGeneratorForcing_continuous_of_classical_slices
    (p : CMParams) {T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V) :
    Continuous (weightedGeneratorForcing p eta
      (coMovingPath c u) (coMovingPath c v) U V t) := by
  let physical : ℝ → ℝ := fun x =>
    (-p.χ) * (Real.exp (eta * x) *
      ((p.m * (coMovingPath c u t x) ^ (p.m - 1) *
            deriv (coMovingPath c u t) x * deriv (coMovingPath c v t) x +
          (coMovingPath c u t x) ^ p.m *
            (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ)) -
        (p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
          (U x) ^ p.m * (V x - (U x) ^ p.γ)))) +
      Real.exp (eta * x) *
        (reactionFun p.α (coMovingPath c u t x) - reactionFun p.α (U x))
  have hphysical : Continuous physical := by
    have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hu : Continuous (coMovingPath c u t) := hu2.continuous
    have hv : Continuous (coMovingPath c v t) := hv2.continuous
    have hUc : Continuous U := hU2.continuous
    have hVc : Continuous V := hV2.continuous
    have hux : Continuous (deriv (coMovingPath c u t)) :=
      hu2.continuous_deriv (by norm_num)
    have hvx : Continuous (deriv (coMovingPath c v t)) :=
      hv2.continuous_deriv (by norm_num)
    have hUx : Continuous (deriv U) := hU2.continuous_deriv (by norm_num)
    have hVx : Continuous (deriv V) := hV2.continuous_deriv (by norm_num)
    have hm0 : 0 ≤ p.m := zero_le_one.trans p.hm
    have hm10 : 0 ≤ p.m - 1 := sub_nonneg.mpr p.hm
    have hgamma0 : 0 ≤ p.γ := zero_le_one.trans p.hγ
    have hupowm : Continuous (fun x => (coMovingPath c u t x) ^ p.m) :=
      (Real.continuous_rpow_const hm0).comp hu
    have hupowm1 : Continuous
        (fun x => (coMovingPath c u t x) ^ (p.m - 1)) :=
      (Real.continuous_rpow_const hm10).comp hu
    have hupowgamma : Continuous
        (fun x => (coMovingPath c u t x) ^ p.γ) :=
      (Real.continuous_rpow_const hgamma0).comp hu
    have hUpowm : Continuous (fun x => (U x) ^ p.m) :=
      (Real.continuous_rpow_const hm0).comp hUc
    have hUpowm1 : Continuous (fun x => (U x) ^ (p.m - 1)) :=
      (Real.continuous_rpow_const hm10).comp hUc
    have hUpowgamma : Continuous (fun x => (U x) ^ p.γ) :=
      (Real.continuous_rpow_const hgamma0).comp hUc
    have hdynamic : Continuous (fun x =>
        p.m * (coMovingPath c u t x) ^ (p.m - 1) *
            deriv (coMovingPath c u t) x * deriv (coMovingPath c v t) x +
          (coMovingPath c u t x) ^ p.m *
            (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ)) :=
      (((continuous_const.mul hupowm1).mul hux).mul hvx).add
        (hupowm.mul (hv.sub hupowgamma))
    have hwave : Continuous (fun x =>
        p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
          (U x) ^ p.m * (V x - (U x) ^ p.γ)) :=
      (((continuous_const.mul hUpowm1).mul hUx).mul hVx).add
        (hUpowm.mul (hVc.sub hUpowgamma))
    have hflux : Continuous (fun x =>
        (-p.χ) * (Real.exp (eta * x) *
          ((p.m * (coMovingPath c u t x) ^ (p.m - 1) *
                deriv (coMovingPath c u t) x *
                deriv (coMovingPath c v t) x +
              (coMovingPath c u t x) ^ p.m *
                (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ)) -
            (p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
              (U x) ^ p.m * (V x - (U x) ^ p.γ))))) :=
      continuous_const.mul (hexp.mul (hdynamic.sub hwave))
    have hreact : Continuous (fun x =>
        Real.exp (eta * x) *
          (reactionFun p.α (coMovingPath c u t x) - reactionFun p.α (U x))) :=
      hexp.mul
        (((continuous_reactionFun (zero_le_one.trans p.hα)).comp hu).sub
          ((continuous_reactionFun (zero_le_one.trans p.hα)).comp hUc))
    exact hflux.add hreact
  apply hphysical.congr
  intro x
  dsimp only [physical]
  unfold weightedGeneratorForcing
  rw [coMovingFluxDerivative_realization_of_classical
      p hsol ht0 htT (hu2.of_le (by norm_num)) hv2,
    waveFluxDerivative_realization p hTW
      (hU2.of_le (by norm_num)) hV2]
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The four corrected lower-order energy densities are exactly the weighted
population multiplied by the named lower-order source. -/
theorem correctedRemainderDensity_eq_population_mul_lowerOrderSource
    (p : CMParams) (eta c : ℝ)
    (u v : ℝ → ℝ → ℝ) (U W Wx Z Zx : ℝ → ℝ) (t x : ℝ) :
    correctedRemainderDensity p eta c u v U W Wx Z Zx t x =
      W x * weightedLowerOrderSource
        p eta c u v U W Wx Z Zx t x := by
  unfold correctedRemainderDensity weightedLowerOrderSource
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- At zero sensitivity the physical generator forcing is exactly the
weighted logistic reaction difference. -/
theorem weightedGeneratorForcing_eq_weightedReactionDifference_of_chi_zero
    (p : CMParams) (hchi : p.χ = 0) (eta : ℝ)
    (u v : ℝ → ℝ → ℝ) (U V : ℝ → ℝ) (t x : ℝ) :
    weightedGeneratorForcing p eta u v U V t x =
      weightedReactionDifference p eta (u t) U x := by
  simp [weightedGeneratorForcing, weightedReactionDifference, hchi]
/-- Static exact-weight `L2` data for the zero-sensitivity physical forcing.
The bound is the ordinary bounded-set Lipschitz bound for the reaction map. -/
theorem weightedGeneratorForcing_chi_zero_l2_data
    (p : CMParams) (hchi : p.χ = 0) {M eta t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hu : IsCUnifBdd (u t)) (hU : IsCUnifBdd U)
    (huM : ∀ x, u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |u t x - U x| ^ 2)) :
    Integrable (fun x : ℝ =>
        weightedGeneratorForcing p eta u v U V t x ^ 2) ∧
      (∫ x : ℝ, weightedGeneratorForcing p eta u v U V t x ^ 2) ≤
        reactionLip p.α M ^ 2 *
          ∫ x : ℝ, Real.exp (2 * eta * x) * |u t x - U x| ^ 2 := by
  simpa only [weightedGeneratorForcing_eq_weightedReactionDifference_of_chi_zero
    p hchi eta u v U V t] using
    (weighted_reaction_difference_L2eta_bounded
      p hM hu hU huM hUM hclose)
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem solution
    (p : CMParams) (hchi : p.χ = 0) {M T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |coMovingPath c u t x - U x| ^ 2)) :
    let W := weightedPopulation eta (coMovingPath c u) U t
    let R := correctedRemainderDensity p eta c
      (coMovingPath c u) (coMovingPath c v) U W
      (weightedPopulationX eta (coMovingPath c u) U t)
      (weightedSignal eta (coMovingPath c v) V t)
      (weightedSignalX eta (coMovingPath c v) V t) t
    Integrable R ∧
      (∫ x : ℝ, R x) ≤
        (eta ^ 2 - c * eta + reactionLip p.α M) *
          ∫ x : ℝ, W x ^ 2 := by
  dsimp only
  let W : ℝ → ℝ :=
    weightedPopulation eta (coMovingPath c u) U t
  let F : ℝ → ℝ := weightedGeneratorForcing p eta
    (coMovingPath c u) (coMovingPath c v) U V t
  let R : ℝ → ℝ := correctedRemainderDensity p eta c
    (coMovingPath c u) (coMovingPath c v) U W
    (weightedPopulationX eta (coMovingPath c u) U t)
    (weightedSignal eta (coMovingPath c v) V t)
    (weightedSignalX eta (coMovingPath c v) V t) t
  have huC : IsCUnifBdd (coMovingPath c u t) := by
    refine ⟨hu2.continuous, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (huM x).1]
    exact (huM x).2
  have hUC : IsCUnifBdd U := by
    refine ⟨hU2.continuous, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (hUM x).1]
    exact (hUM x).2
  have hW2 : Integrable (fun x => W x ^ 2) := by
    dsimp only [W]
    exact weightedPopulation_sq_integrable_of_weighted_difference hclose
  have hF2 : Integrable (fun x => F x ^ 2) := by
    dsimp only [F]
    exact (weightedGeneratorForcing_chi_zero_l2_data
      p hchi hM huC hUC huM hUM hclose).1
  have hWcont : Continuous W := by
    dsimp only [W]
    unfold weightedPopulation
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        (hu2.continuous.sub hU2.continuous)
  have hFcont : Continuous F := by
    dsimp only [F]
    exact weightedGeneratorForcing_continuous_of_classical_slices
      p hsol ht0 htT hTW hu2 hv2 hU2 hV2
  have hWF : Integrable (fun x => W x * F x) :=
    integrable_mul_of_sq_integrable_of_continuous
      hWcont hFcont hW2 hF2
  have hgrowth : Integrable (fun x =>
      (eta ^ 2 - c * eta) * W x ^ 2) :=
    hW2.const_mul (eta ^ 2 - c * eta)
  have hR : Integrable R := by
    refine (hWF.add hgrowth).congr (Eventually.of_forall fun x => ?_)
    have hsource :=
      weightedLowerOrderSource_sub_growth_eq_generatorForcing
        p (eta := eta) (c := c) hsol ht0 htT hTW
          (huM x).1 (hTW.U_pos x).le
          (hu2.of_le (by norm_num)) hv2
          (hU2.of_le (by norm_num)) hV2
    change W x * F x + (eta ^ 2 - c * eta) * W x ^ 2 = R x
    rw [show F x =
        weightedLowerOrderSource p eta c
            (coMovingPath c u) (coMovingPath c v) U W
            (weightedPopulationX eta (coMovingPath c u) U t)
            (weightedSignal eta (coMovingPath c v) V t)
            (weightedSignalX eta (coMovingPath c v) V t) t x -
          (eta ^ 2 - c * eta) * W x by
        simpa only [F, W] using hsource.symm]
    rw [show R x = W x * weightedLowerOrderSource p eta c
          (coMovingPath c u) (coMovingPath c v) U W
          (weightedPopulationX eta (coMovingPath c u) U t)
          (weightedSignal eta (coMovingPath c v) V t)
          (weightedSignalX eta (coMovingPath c v) V t) t x by
      simpa only [R] using
        correctedRemainderDensity_eq_population_mul_lowerOrderSource
          p eta c (coMovingPath c u) (coMovingPath c v) U W
            (weightedPopulationX eta (coMovingPath c u) U t)
            (weightedSignal eta (coMovingPath c v) V t)
            (weightedSignalX eta (coMovingPath c v) V t) t x]
    ring
  have hLip : 0 ≤ reactionLip p.α M := reactionLip_nonneg p.hα hM
  have hFpoint : ∀ x, |F x| ≤ reactionLip p.α M * |W x| := by
    intro x
    have hr := reaction_increment_abs_le p.hα hM (hUM x) (huM x)
    rw [show F x = weightedReactionDifference p eta
        (coMovingPath c u t) U x by
      exact weightedGeneratorForcing_eq_weightedReactionDifference_of_chi_zero
        p hchi eta (coMovingPath c u) (coMovingPath c v) U V t x]
    unfold weightedReactionDifference W weightedPopulation
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (eta * x) *
          |reactionFun p.α (coMovingPath c u t x) - reactionFun p.α (U x)| ≤
        Real.exp (eta * x) *
          (reactionLip p.α M * |coMovingPath c u t x - U x|) :=
        mul_le_mul_of_nonneg_left hr (Real.exp_nonneg _)
      _ = reactionLip p.α M *
          (Real.exp (eta * x) * |coMovingPath c u t x - U x|) := by ring
  have hWFpoint : ∀ x, W x * F x ≤ reactionLip p.α M * W x ^ 2 := by
    intro x
    calc
      W x * F x ≤ |W x * F x| := le_abs_self _
      _ = |W x| * |F x| := abs_mul _ _
      _ ≤ |W x| * (reactionLip p.α M * |W x|) :=
        mul_le_mul_of_nonneg_left (hFpoint x) (abs_nonneg _)
      _ = reactionLip p.α M * W x ^ 2 := by
        rw [← sq_abs]
        ring
  have hpoint : ∀ x, R x ≤
      (eta ^ 2 - c * eta + reactionLip p.α M) * W x ^ 2 := by
    intro x
    have hsource :=
      weightedLowerOrderSource_sub_growth_eq_generatorForcing
        p (eta := eta) (c := c) hsol ht0 htT hTW
          (huM x).1 (hTW.U_pos x).le
          (hu2.of_le (by norm_num)) hv2
          (hU2.of_le (by norm_num)) hV2
    have hReq : R x = W x * F x +
        (eta ^ 2 - c * eta) * W x ^ 2 := by
      rw [show R x = W x * weightedLowerOrderSource p eta c
            (coMovingPath c u) (coMovingPath c v) U W
            (weightedPopulationX eta (coMovingPath c u) U t)
            (weightedSignal eta (coMovingPath c v) V t)
            (weightedSignalX eta (coMovingPath c v) V t) t x by
        simpa only [R] using
          correctedRemainderDensity_eq_population_mul_lowerOrderSource
            p eta c (coMovingPath c u) (coMovingPath c v) U W
              (weightedPopulationX eta (coMovingPath c u) U t)
              (weightedSignal eta (coMovingPath c v) V t)
              (weightedSignalX eta (coMovingPath c v) V t) t x]
      rw [show weightedLowerOrderSource p eta c
            (coMovingPath c u) (coMovingPath c v) U W
            (weightedPopulationX eta (coMovingPath c u) U t)
            (weightedSignal eta (coMovingPath c v) V t)
            (weightedSignalX eta (coMovingPath c v) V t) t x =
          F x + (eta ^ 2 - c * eta) * W x by
        dsimp only [F, W]
        linarith [hsource]]
      ring
    rw [hReq]
    nlinarith [hWFpoint x]
  refine ⟨hR, ?_⟩
  calc
    (∫ x : ℝ, R x) ≤ ∫ x : ℝ,
        (eta ^ 2 - c * eta + reactionLip p.α M) * W x ^ 2 :=
      integral_mono_ae hR
        (hW2.const_mul (eta ^ 2 - c * eta + reactionLip p.α M))
        (Eventually.of_forall hpoint)
    _ = (eta ^ 2 - c * eta + reactionLip p.α M) *
        ∫ x : ℝ, W x ^ 2 := by rw [integral_const_mul]
