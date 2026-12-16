-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_wholeLineCauchyBUCMildFixedPoint_weighted_population_H1_trajectory_data
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:40:39.858347+00:00
-- url     : https://prove2.me/submissions/6d652780-4f9e-47d4-aa9a-376ce777d7e7

import Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
import Definitions.hex_11.hex_ba.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityActualL2History
import Definitions.hex_a0.hex_3a.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityBoundedDriftRestart
import Definitions.hex_a5.hex_b6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingWindowNatural
import Definitions.hex_88.hex_5c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2History
import Definitions.hex_9e.hex_98.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityNaturalPointwiseData
import Definitions.hex_a3.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIdentity
import Definitions.hex_2e.hex_f5.Def_Chemotaxis_Paper1_WholeLineWeightedRegularitySlice
import Definitions.hex_62.hex_51.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTimeClosure
import Mathlib
import Theorems.hex_61.hex_28.Thm_Chemotaxis_Paper1_bounded_solution_unique_of_iteratedDeriv_two_eq
import Theorems.hex_bb.hex_c3.Thm_Chemotaxis_Paper1_exists_bound_capWeighted_coMoving_bucMildPicardFrom_differenceL2_le_damped
import Theorems.hex_b7.hex_db.Thm_Chemotaxis_Paper1_exists_uniform_weightedGeneratorForcing_square_bound_mildFixedPoint_wave
import Theorems.hex_de.hex_b8.Thm_Chemotaxis_Paper1_exists_weightedMovingHeatFullGeneratorCandidate_uniform_sqrt_holder
import Theorems.hex_df.hex_cb.Thm_Chemotaxis_Paper1_exists_weightedMovingHeatFullGradientCandidate_natural_closed_window
import Theorems.hex_30.hex_92.Thm_Chemotaxis_Paper1_exists_wholeLineCauchyBUCMildFixedPoint_time_sqrt_holder_positive_window
import Theorems.hex_a3.hex_46.Thm_Chemotaxis_Paper1_weightedMovingHeatEta_history_local_prod_integrable_of_uniform_square_bound
import Theorems.hex_75.hex_52.Thm_Chemotaxis_Paper1_weightedMovingHeatFullGenerator_local_integrable_bound
import Theorems.hex_52.hex_2e.Thm_Chemotaxis_Paper1_weightedMovingHeatSlopeErrorSchurData_toCLM_eq
import Theorems.hex_37.hex_a1.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_drift_restart
import Theorems.hex_8a.hex_c7.Thm_Chemotaxis_Paper1_wholeLineCauchyFluxSourceTrajectory_deriv_time_holder_positive_window
import Theorems.hex_57.hex_01.Thm_Chemotaxis_Paper1_wholeLineTranslatedProfileTrajectoryFrom_isFixedPt

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real
noncomputable section
theorem heatSemigroup_add {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    heatSemigroup t (fun y => f y + g y) x =
    heatSemigroup t f x + heatSemigroup t g x := by
  simpa [heatSemigroup, mul_add] using MeasureTheory.integral_add hf hg
theorem modifiedSemigroup_add {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    modifiedSemigroup t (fun y => f y + g y) x =
    modifiedSemigroup t f x + modifiedSemigroup t g x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_add x hf hg]
  ring
theorem modifiedSemigroup_add_bounded {f g : ℝ → ℝ} {Mf Mg t : ℝ}
    (hf_bound : ∀ x, |f x| ≤ Mf) (hg_bound : ∀ x, |g x| ≤ Mg)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (ht : 0 < t) :
    ∀ x, modifiedSemigroup t (fun y => f y + g y) x =
      modifiedSemigroup t f x + modifiedSemigroup t g x := by
  intro x
  exact modifiedSemigroup_add x
    (heatKernel_mul_bounded_integrable ht x hf_bound hf_meas)
    (heatKernel_mul_bounded_integrable ht x hg_bound hg_meas)
theorem modifiedSemigroup_const_mul (a : ℝ) (f : ℝ → ℝ) (t x : ℝ) :
    modifiedSemigroup t (fun y => a * f y) x =
    a * modifiedSemigroup t f x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_const_mul]
  ring
theorem heatSemigroup_sub {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    heatSemigroup t (fun y => f y - g y) x =
    heatSemigroup t f x - heatSemigroup t g x := by
  simpa [heatSemigroup, mul_sub] using MeasureTheory.integral_sub hf hg
theorem modifiedSemigroup_sub {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    modifiedSemigroup t (fun y => f y - g y) x =
    modifiedSemigroup t f x - modifiedSemigroup t g x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_sub x hf hg]
  ring
theorem modifiedSemigroup_sub_bounded {f g : ℝ → ℝ} {Mf Mg t : ℝ}
    (hf_bound : ∀ x, |f x| ≤ Mf) (hg_bound : ∀ x, |g x| ≤ Mg)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (ht : 0 < t) :
    ∀ x, modifiedSemigroup t (fun y => f y - g y) x =
      modifiedSemigroup t f x - modifiedSemigroup t g x := by
  intro x
  exact modifiedSemigroup_sub x
    (heatKernel_mul_bounded_integrable ht x hf_bound hf_meas)
    (heatKernel_mul_bounded_integrable ht x hg_bound hg_meas)
end
end Chemotaxis.PDE
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem HasWaveUpperTailBound.isBddFun
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) :
    IsBddFun U := by
  refine ⟨MChi p, ?_⟩
  intro x
  rw [abs_of_nonneg (h.pos x).le]
  exact h.le_MChi x
theorem HasWaveUpperTailBound.isCUnifBdd_of_continuous
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (hU_cont : Continuous U) :
    IsCUnifBdd U :=
  ⟨hU_cont, h.isBddFun⟩
theorem HasWaveUpperTailBound.inWaveTrapSet
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (hU : IsCUnifBdd U) :
    InWaveTrapSet (kappa c) (MChi p) U := by
  refine ⟨hU, ?_⟩
  intro x
  exact ⟨(h.pos x).le, by simpa [upperBarrier] using (h x).2⟩
theorem Lemma_5_1_signal_bound_for_frozenElliptic
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∀ x,
      |frozenElliptic p U x| ≤ (MChi p) ^ p.γ ∧
        |deriv (frozenElliptic p U) x| ≤ (MChi p) ^ p.γ := by
  intro x
  have hM_pos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have htrap : InWaveTrapSet (kappa c) (MChi p) U :=
    hbound.inWaveTrapSet hU
  have hU_nonneg : ∀ y, 0 ≤ U y := fun y => (hbound.pos y).le
  have hV_nonneg : 0 ≤ frozenElliptic p U x :=
    frozenElliptic_nonneg p hU_nonneg x
  have hV_le : frozenElliptic p U x ≤ (MChi p) ^ p.γ :=
    frozenElliptic_le_rpow_of_inWaveTrapSet p hM_pos htrap x
  have hV_abs : |frozenElliptic p U x| ≤ (MChi p) ^ p.γ := by
    simpa [abs_of_nonneg hV_nonneg] using hV_le
  have hV_deriv_abs :
      |deriv (frozenElliptic p U) x| ≤ frozenElliptic p U x :=
    frozenElliptic_deriv_abs_le p hU hU_nonneg x
  exact ⟨hV_abs, le_trans hV_deriv_abs hV_le⟩
/-- Chemotaxis derivative expansion via product rule + V'' substitution.
For a traveling wave (U,V), the chemotaxis term `deriv (U^m · V')` admits
a closed-form expansion using `ode_V` (which gives V'' = V - U^γ)
and the product rule, provided U and V' are differentiable at x. -/
theorem wave_chemotaxis_deriv_expand
    (p : CMParams) {U V : ℝ → ℝ} {x : ℝ}
    (hU_diff : DifferentiableAt ℝ U x)
    (hVderiv_diff : DifferentiableAt ℝ (deriv V) x)
    (hU_nonneg : 0 ≤ U x)
    (hode_V : iteratedDeriv 2 V x = V x - (U x) ^ p.γ) :
    deriv (fun y => (U y) ^ p.m * deriv V y) x =
      deriv U x * p.m * (U x) ^ (p.m - 1) * deriv V x +
        (U x) ^ p.m * (V x - (U x) ^ p.γ) := by
  have _ := hU_nonneg
  have hU_pow_deriv : HasDerivAt (fun y => (U y) ^ p.m)
      (deriv U x * p.m * (U x) ^ (p.m - 1)) x :=
    hU_diff.hasDerivAt.rpow_const (Or.inr p.hm)
  have hiD2 : iteratedDeriv 2 V x = deriv (deriv V) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hV_deriv : HasDerivAt (deriv V) (V x - (U x) ^ p.γ) x := by
    have h : deriv (deriv V) x = V x - (U x) ^ p.γ := by
      rw [← hiD2]; exact hode_V
    exact hVderiv_diff.hasDerivAt.congr_deriv h
  have hprod := hU_pow_deriv.mul hV_deriv
  have hfun_eq :
      (fun y => (U y) ^ p.m * deriv V y) =
      (fun y => (U y) ^ p.m) * deriv V := by
    ext y; simp [Pi.mul_apply]
  rw [hfun_eq, hprod.deriv]
/-- MChi ≥ 1 for any traveling wave with tail bound (since U → 1 at -∞). -/
theorem MChi_ge_one_of_travelingWave
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) (hbound : HasWaveUpperTailBound p c U) :
    1 ≤ MChi p := by
  by_contra hcontra
  push Not at hcontra
  have hU_to_one : Tendsto U atBot (𝓝 1) := hTW.lim_neg_inf.1
  have hev : ∀ᶠ N in atBot, MChi p < U N :=
    hU_to_one (Ioi_mem_nhds hcontra)
  obtain ⟨N, hN⟩ := hev.exists
  exact absurd (hbound.le_MChi N) (not_le.mpr hN)
/-- W = V - FE is C² globally if V and FE both are. -/
theorem W_C2_globally_of_V_C2_globally
    {V FE : ℝ → ℝ}
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hFE_diff : Differentiable ℝ FE)
    (hFE_deriv_diff : Differentiable ℝ (deriv FE)) :
    Differentiable ℝ (fun y => V y - FE y) ∧
    Differentiable ℝ (deriv (fun y => V y - FE y)) := by
  refine ⟨hV_diff.sub hFE_diff, ?_⟩
  have h_deriv_eq : deriv (fun y => V y - FE y) = fun y => deriv V y - deriv FE y := by
    funext y
    exact deriv_sub (hV_diff y) (hFE_diff y)
  rw [h_deriv_eq]
  exact hV_deriv_diff.sub hFE_deriv_diff
/-- frozenElliptic is bounded (signal bound from Lemma 5.1). -/
theorem frozenElliptic_bounded
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∃ M : ℝ, ∀ x, |frozenElliptic p U x| ≤ M := by
  refine ⟨(MChi p) ^ p.γ, fun x => ?_⟩
  exact (Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound x).1
/-- deriv frozenElliptic is bounded. -/
theorem frozenElliptic_deriv_bounded
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∃ M : ℝ, ∀ x, |deriv (frozenElliptic p U) x| ≤ M := by
  refine ⟨(MChi p) ^ p.γ, fun x => ?_⟩
  exact (Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound x).2
/-- KEY APPLICATION: Under V's C² regularity (Differentiable + deriv V Differentiable)
+ V bounded + deriv V bounded + V satisfies the iteratedDeriv ODE + frozenElliptic
satisfies its ODE: V = frozenElliptic p U.

This uses bounded_solution_unique_of_iteratedDeriv_two_eq.
Currently this requires V C² as input — the regularity bootstrap from continuous to
C² is the missing piece (requires Picard-Lindelöf application). -/
theorem V_eq_frozenElliptic_strong
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hbound : HasWaveUpperTailBound p c U)
    (hU_cont : Continuous U)
    (hode_V : ∀ x, iteratedDeriv 2 V x - V x + (U x) ^ p.γ = 0)
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hV_bdd : ∃ M : ℝ, ∀ x, |V x| ≤ M)
    (hV_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv V x| ≤ M) :
    V = frozenElliptic p U := by
  have hU_bdd : IsCUnifBdd U := hbound.isCUnifBdd_of_continuous hU_cont
  have hU_nn : ∀ x, 0 ≤ U x := fun x => (hbound.pos x).le
  -- W = V - frozenElliptic
  set W : ℝ → ℝ := fun x => V x - frozenElliptic p U x with hW_def
  -- W is C² globally
  have hW_C2 : Differentiable ℝ W ∧ Differentiable ℝ (deriv W) :=
    W_C2_globally_of_V_C2_globally hV_diff hV_deriv_diff
      (frozenElliptic_differentiable p hU_bdd hU_nn)
      (fun x => frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
  -- W satisfies W'' = W
  have hW_ode : ∀ x, deriv (deriv W) x = W x := by
    intro x
    have hV_eq : deriv (deriv V) x = V x - (U x) ^ p.γ := by
      have h := hode_V x
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
      linarith
    have hFE_eq : deriv (deriv (frozenElliptic p U)) x =
        frozenElliptic p U x - (U x) ^ p.γ :=
      frozenElliptic_deriv_deriv_eq p hU_bdd hU_nn x
    have h_deriv_W_eq : deriv W = fun y => deriv V y - deriv (frozenElliptic p U) y := by
      funext y
      exact deriv_sub (hV_diff y) (frozenElliptic_differentiable p hU_bdd hU_nn y)
    have h_dd_W : deriv (deriv W) x = deriv (deriv V) x - deriv (deriv (frozenElliptic p U)) x := by
      rw [h_deriv_W_eq]
      exact deriv_sub (hV_deriv_diff x) (frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
    rw [h_dd_W, hV_eq, hFE_eq]
    change V x - (U x) ^ p.γ - (frozenElliptic p U x - (U x) ^ p.γ) = W x
    rw [hW_def]; ring
  -- W bounded
  have hW_bdd : ∃ M : ℝ, ∀ x, |W x| ≤ M := by
    obtain ⟨MV, hMV⟩ := hV_bdd
    have hFE := frozenElliptic_bounded p hU_bdd hbound
    obtain ⟨MFE, hMFE⟩ := hFE
    refine ⟨MV + MFE, fun x => ?_⟩
    have h1 : |W x| ≤ |V x| + |frozenElliptic p U x| := by
      rw [hW_def]; exact abs_sub _ _
    linarith [hMV x, hMFE x]
  -- deriv W bounded
  have hW_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv W x| ≤ M := by
    obtain ⟨MV', hMV'⟩ := hV_deriv_bdd
    have hFE := frozenElliptic_deriv_bounded p hU_bdd hbound
    obtain ⟨MFE', hMFE'⟩ := hFE
    refine ⟨MV' + MFE', fun x => ?_⟩
    have h_deriv_W_eq : deriv W x = deriv V x - deriv (frozenElliptic p U) x :=
      deriv_sub (hV_diff x) (frozenElliptic_differentiable p hU_bdd hU_nn x)
    rw [h_deriv_W_eq]
    have h1 : |deriv V x - deriv (frozenElliptic p U) x| ≤
        |deriv V x| + |deriv (frozenElliptic p U) x| := abs_sub _ _
    linarith [hMV' x, hMFE' x]
  -- iteratedDeriv 2 W x = W x (using deriv (deriv W) form)
  have hW_iD2 : ∀ x, deriv (deriv W) x = W x := hW_ode
  -- Apply bounded_solution_unique
  have h_W_zero : ∀ x, W x = 0 :=
    bounded_solution_unique_of_iteratedDeriv_two_eq hW_C2.1 hW_C2.2 hW_iD2
      hW_bdd hW_deriv_bdd
  funext x
  have := h_W_zero x
  change V x = frozenElliptic p U x
  rw [hW_def] at this
  linarith
/-- TravelingWaveRegularity directly gives V bounded. -/
theorem V_bdd_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ M : ℝ, ∀ x, |V x| ≤ M :=
  ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).1⟩
/-- TravelingWaveRegularity directly gives deriv V bounded. -/
theorem V_deriv_bdd_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ M : ℝ, ∀ x, |deriv V x| ≤ M :=
  ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).2⟩
/-- Cleanest bridge IsTravelingWave + Regularity → V = frozenElliptic. -/
theorem IsTravelingWave.V_eq_frozenElliptic_full
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V) :
    V = frozenElliptic p U :=
  V_eq_frozenElliptic_strong hbound hreg.U_cont hTW.ode_V
    (fun x => hreg.V_diff x) (fun x => hreg.V_deriv_diff x)
    (V_bdd_of_TravelingWaveRegularity hreg)
    (V_deriv_bdd_of_TravelingWaveRegularity hreg)
end
end Chemotaxis.Paper1
end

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
/-- The formal weighted first population derivative is the actual spatial
derivative. -/
theorem weightedPopulation_space_hasDerivAt
    {η t x : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu : DifferentiableAt ℝ (u t) x) (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (weightedPopulation η u U t)
      (weightedPopulationX η u U t x) x := by
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (η * y))
      (η * Real.exp (η * x)) x := by
    simpa only [id_eq, mul_one, one_mul, mul_comm] using
      (((hasDerivAt_id x).const_mul η).exp)
  have hsub := hu.hasDerivAt.sub hU.hasDerivAt
  have hprod := hexp.mul hsub
  change HasDerivAt (fun y => Real.exp (η * y) * (u t y - U y))
    (η * (Real.exp (η * x) * (u t x - U x)) +
      Real.exp (η * x) * (deriv (u t) x - deriv U x)) x
  refine hprod.congr_deriv ?_
  simp only [Pi.sub_apply]
  ring
/-- The formal weighted material-time density is the genuine time derivative
of the weighted moving-frame perturbation under joint differentiability. -/
theorem weightedPopulation_time_hasDerivAt_of_joint
    {η c t x : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hjoint : HasFDerivAt
      (fun q : ℝ × ℝ => u q.1 q.2)
      (deriv (fun s => u s (x + c * t)) t •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (u t) (x + c * t) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t, x + c * t)) :
    HasDerivAt
      (fun s => weightedPopulation η (coMovingPath c u) U s x)
      (weightedPopulationT η (coMovingMaterialTime c u) t x) t := by
  have hmove := coMovingPath_hasDerivAt_of_joint
    (c := c) (t := t) (x := x) hjoint
  have hsub := hmove.sub_const (U x)
  have hmul := hsub.const_mul (Real.exp (η * x))
  simpa [weightedPopulation, weightedPopulationT] using hmul
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- A local power modulus on time differences gives a continuous
Banach-valued trajectory.  The unit-radius guard is exactly the one exported
by `exists_expWeightedL2_holder_of_weightGap`. -/
theorem continuous_of_local_rpow_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {theta C : ℝ} (htheta : 0 < theta)
    {Z : ℝ → E}
    (hholder : ∀ s t, |s - t| ≤ 1 →
      ‖Z s - Z t‖ ≤ C * |s - t| ^ theta) :
    Continuous Z := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hmajorTendsto : Tendsto
      (fun s : ℝ => C * |s - t| ^ theta) (nhds t) (nhds 0) := by
    have hcont : Continuous (fun s : ℝ => C * |s - t| ^ theta) :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).abs.rpow_const
          (fun _ => Or.inr htheta.le))
    have ht : Tendsto (fun s : ℝ => C * |s - t| ^ theta)
        (nhds t) (nhds (C * |t - t| ^ theta)) := hcont.continuousAt
    simpa only [sub_self, abs_zero, Real.zero_rpow (ne_of_gt htheta),
      mul_zero] using ht
  have hbound : ∀ᶠ s in nhds t,
      ‖Z s - Z t‖ ≤ C * |s - t| ^ theta := by
    filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with s hs
    apply hholder s t
    have hs' : dist s t < 1 := by
      simpa only [Metric.mem_ball, dist_comm] using hs
    simpa only [Real.dist_eq] using hs'.le
  exact squeeze_zero'
    (Eventually.of_forall fun s => norm_nonneg (Z s - Z t))
    hbound hmajorTendsto
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineRealL2Section_coe_ae
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s : ι) :
    (((wholeLineRealL2Section g hg_meas hg2 s : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] g s) := by
  exact wholeLineRealL2OfSqIntegrable_coe_ae
    (g s) (hg_meas s) (hg2 s)
theorem wholeLineRealL2Section_norm_sq
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s : ι) :
    ‖wholeLineRealL2Section g hg_meas hg2 s‖ ^ 2 = ∫ x : ℝ, g s x ^ 2 := by
  exact wholeLineRealL2OfSqIntegrable_norm_sq
    (g s) (hg_meas s) (hg2 s)
/-- The squared distance between two canonical `L²` sections is the concrete
square integral of the difference of their representatives. -/
theorem wholeLineRealL2Section_norm_sub_sq
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s t : ι) :
    ‖wholeLineRealL2Section g hg_meas hg2 s -
        wholeLineRealL2Section g hg_meas hg2 t‖ ^ 2 =
      ∫ x : ℝ, (g s x - g t x) ^ 2 := by
  let Zs := wholeLineRealL2Section g hg_meas hg2 s
  let Zt := wholeLineRealL2Section g hg_meas hg2 t
  have hrep :
      (((Zs - Zt : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => g s x - g t x) := by
    filter_upwards [
      Lp.coeFn_sub Zs Zt,
      wholeLineRealL2Section_coe_ae g hg_meas hg2 s,
      wholeLineRealL2Section_coe_ae g hg_meas hg2 t]
      with x hsub hs ht
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hs, ht]
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
    (Zs - Zt) (Zs - Zt) hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [Zs, Zt, pow_two] using hinner.symm
/-- Scalar `L²` convergence of the representatives gives continuity of the
canonical `L²` section.  This is the deterministic replacement for choosing
an unrelated `L²` witness at each time. -/
theorem wholeLineRealL2Section_continuous_of_integral_sub_sq_tendsto_zero
    {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (hlim : ∀ t, Tendsto
      (fun s => ∫ x : ℝ, (g s x - g t x) ^ 2)
      (nhds t) (nhds 0)) :
    Continuous (wholeLineRealL2Section g hg_meas hg2) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hlim t)
  have hsqrt0 : Tendsto
      (fun s => Real.sqrt (∫ x : ℝ, (g s x - g t x) ^ 2))
      (nhds t) (nhds 0) := by
    have hsimpa := hsqrt
    simp only [Real.sqrt_zero] at hsimpa ⊢; exact hsimpa
  refine hsqrt0.congr' (Eventually.of_forall fun s => ?_)
  rw [← wholeLineRealL2Section_norm_sub_sq g hg_meas hg2]
  exact Real.sqrt_sq (norm_nonneg _)
/-- A Bochner integral in the whole-line `L²` space agrees almost everywhere
with the pointwise scalar integral of any representative, provided only local
product integrability on finite-measure spatial windows.  No global spatial
`L¹` hypothesis is imposed. -/
theorem wholeLineRealL2_integral_coe_ae_of_local_prod_integrable
    {ι : Type*} [MeasurableSpace ι]
    {μ : Measure ι} [SigmaFinite μ]
    {Z : ι → WholeLineRealL2} {g : ι → ℝ → ℝ}
    (hZint : Integrable Z μ)
    (hrep : ∀ᵐ s ∂μ,
      (((Z s : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g s))
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ι × ℝ => A.indicator (g z.1) z.2)
        (μ.prod volume)) :
    ((((∫ s, Z s ∂μ) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s, g s x ∂μ) := by
  let H : WholeLineRealL2 := ∫ s, Z s ∂μ
  let h : ℝ → ℝ := fun x => ∫ s, g s x ∂μ
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro A hA hAfin
    exact integrableOn_Lp_of_measure_ne_top H
      fact_one_le_two_ennreal.elim hAfin.ne
  · intro A hA hAfin
    have hprod := hlocal A hA hAfin
    have hxint : Integrable
        (fun x => ∫ s, A.indicator (g s) x ∂μ) volume :=
      hprod.integral_prod_right
    apply (integrable_indicator_iff hA).mp
    refine hxint.congr ?_
    filter_upwards with x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, integral_zero]
  · intro A hA hAfin
    let I : WholeLineRealL2 :=
      indicatorConstLp 2 hA hAfin.ne (1 : ℝ)
    have hinner_integral :
        (⟪I, H⟫ : ℝ) = ∫ s, (⟪I, Z s⟫ : ℝ) ∂μ := by
      dsimp only [H]
      exact ((innerSL ℝ I).integral_comp_comm hZint).symm
    have hinner_rep : ∀ᵐ s ∂μ,
        (⟪I, Z s⟫ : ℝ) = ∫ x in A, g s x := by
      filter_upwards [hrep] with s hs
      have hI := L2.inner_indicatorConstLp_one hA hAfin.ne (Z s)
      rw [show I = indicatorConstLp 2 hA hAfin.ne (1 : ℝ) by rfl]
      refine hI.trans (setIntegral_congr_ae hA ?_)
      filter_upwards [hs] with x hx
      exact fun _ => hx
    have hswap := integral_integral_swap
      (μ := μ) (ν := volume)
      (f := fun s x => A.indicator (g s) x)
      (hlocal A hA hAfin)
    have hswap' :
        (∫ s, ∫ x in A, g s x ∂volume ∂μ) =
          ∫ x in A, ∫ s, g s x ∂μ ∂volume := by
      calc
        (∫ s, ∫ x in A, g s x ∂volume ∂μ) =
            ∫ s, ∫ x, A.indicator (g s) x ∂volume ∂μ := by
          simp only [integral_indicator hA]
        _ = ∫ x, ∫ s, A.indicator (g s) x ∂μ ∂volume := hswap
        _ = ∫ x, A.indicator (fun x => ∫ s, g s x ∂μ) x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          by_cases hx : x ∈ A
          · simp only [Set.indicator_of_mem hx]
          · simp only [Set.indicator_of_notMem hx, integral_zero]
        _ = ∫ x in A, ∫ s, g s x ∂μ ∂volume := by
          rw [integral_indicator hA]
    calc
      (∫ x in A, (H : ℝ → ℝ) x) = (⟪I, H⟫ : ℝ) :=
        (L2.inner_indicatorConstLp_one hA hAfin.ne H).symm
      _ = ∫ s, (⟪I, Z s⟫ : ℝ) ∂μ := hinner_integral
      _ = ∫ s, ∫ x in A, g s x ∂volume ∂μ :=
        integral_congr_ae hinner_rep
      _ = ∫ x in A, ∫ s, g s x ∂μ ∂volume := hswap'
      _ = ∫ x in A, h x ∂volume := by rfl
/-- Interval-integral specialization of the local Bochner/Fubini bridge. -/
theorem wholeLineRealL2_intervalIntegral_coe_ae_of_local_prod_integrable
    {a b : ℝ} (hab : a ≤ b)
    {Z : ℝ → WholeLineRealL2} {g : ℝ → ℝ → ℝ}
    (hZint : IntervalIntegrable Z volume a b)
    (hrep : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      (((Z s : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g s))
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ℝ × ℝ => A.indicator (g z.1) z.2)
        ((volume.restrict (Set.Ioc a b)).prod volume)) :
    ((((∫ s in a..b, Z s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s in a..b, g s x) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  change
    ((((∫ s, Z s ∂(volume.restrict (Set.Ioc a b))) : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ s, g s x ∂(volume.restrict (Set.Ioc a b)))
  exact wholeLineRealL2_integral_coe_ae_of_local_prod_integrable
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hZint)
    hrep hlocal
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Pointwise convergence together with a uniform square-integral bound
puts the limit in `L2`.  This is the endpoint-safe Fatou step used after the
generator cancellation; no dominating function is assumed. -/
theorem integrable_sq_of_pointwise_tendsto_of_uniform_integral_le
    {G : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hG_meas : ∀ n, AEStronglyMeasurable (G n) volume)
    (hG_sq : ∀ n, Integrable (fun x : ℝ => (G n x) ^ 2) volume)
    (hbound : ∀ n, (∫ x : ℝ, (G n x) ^ 2) ≤ C)
    (hconv : ∀ x, Tendsto (fun n => G n x) atTop (nhds (f x))) :
    Integrable (fun x : ℝ => (f x) ^ 2) volume ∧
      (∫ x : ℝ, (f x) ^ 2) ≤ C := by
  let H : ℕ → ℝ → ℝ := fun n x => (G n x) ^ 2
  let F : ℝ → ℝ := fun x => (f x) ^ 2
  have hHF : ∀ᵐ x ∂volume, Tendsto (fun n => H n x) atTop (nhds (F x)) := by
    filter_upwards with x
    exact (continuous_pow 2).continuousAt.tendsto.comp (hconv x)
  have hHmeas : ∀ n, AEStronglyMeasurable (H n) volume := by
    intro n
    exact (hG_meas n).pow 2
  have hlintegral_le : ∀ n,
      (∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) ≤ ENNReal.ofReal C := by
    intro n
    have hnonneg : ∀ x : ℝ, 0 ≤ H n x := fun x => sq_nonneg _
    calc
      (∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) =
          ∫⁻ x : ℝ, ENNReal.ofReal (H n x) ∂volume := by
        apply lintegral_congr
        intro x
        exact Real.enorm_of_nonneg (hnonneg x)
      _ = ENNReal.ofReal (∫ x : ℝ, H n x) :=
        (ofReal_integral_eq_lintegral_ofReal (by
          simpa only [H] using hG_sq n)
          (Eventually.of_forall hnonneg)).symm
      _ ≤ ENNReal.ofReal C := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [H] using hbound n
  have hliminf_le :
      liminf (fun n => ∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) atTop ≤
        ENNReal.ofReal C :=
    liminf_le_of_frequently_le' (Frequently.of_forall hlintegral_le)
  have hliminf_ne :
      liminf (fun n => ∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) atTop ≠ ⊤ :=
    (lt_of_le_of_lt hliminf_le ENNReal.ofReal_lt_top).ne
  have hFint : Integrable F volume :=
    MeasureTheory.integrable_of_tendsto hHF hHmeas hliminf_ne
  refine ⟨by simpa only [F] using hFint, ?_⟩
  have hfatou :
      (∫⁻ x : ℝ, ‖F x‖ₑ ∂volume) ≤
        liminf (fun n => ∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) atTop :=
    lintegral_enorm_le_liminf_of_tendsto hHF
      (fun n => (hHmeas n).aemeasurable.enorm)
  have hlintegralF_le :
      (∫⁻ x : ℝ, ‖F x‖ₑ ∂volume) ≤ ENNReal.ofReal C :=
    hfatou.trans hliminf_le
  have hF_nonneg : ∀ x : ℝ, 0 ≤ F x := fun x => sq_nonneg _
  have hlintegralF_eq :
      (∫⁻ x : ℝ, ‖F x‖ₑ ∂volume) =
        ENNReal.ofReal (∫ x : ℝ, F x) := by
    calc
      (∫⁻ x : ℝ, ‖F x‖ₑ ∂volume) =
          ∫⁻ x : ℝ, ENNReal.ofReal (F x) ∂volume := by
        apply lintegral_congr
        intro x
        exact Real.enorm_of_nonneg (hF_nonneg x)
      _ = ENNReal.ofReal (∫ x : ℝ, F x) :=
        (ofReal_integral_eq_lintegral_ofReal hFint
          (Eventually.of_forall hF_nonneg)).symm
  have hC : 0 ≤ C := by
    have hzero : 0 ≤ ∫ x : ℝ, (G 0 x) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    exact hzero.trans (hbound 0)
  rw [hlintegralF_eq, ENNReal.ofReal_le_ofReal_iff hC] at hlintegralF_le
  simpa only [F] using hlintegralF_le
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Pointwise form of the positive-window `1/2`-Holder estimate. -/
theorem exists_wholeLineCauchyBUCMildFixedPoint_time_pointwise_sqrt_holder_positive_window
    (p : CMParams) {M T a b theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        |t - s| ≤ 1 →
        |(wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t).1 x -
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1 x| ≤
          H * |t - s| ^ (1 / 2 : ℝ) := by
  rcases
      exists_wholeLineCauchyBUCMildFixedPoint_time_sqrt_holder_positive_window
        p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
          heta0 heta1 hrel hstrip with
    ⟨H, hH, htime⟩
  refine ⟨H, hH, ?_⟩
  intro s hs t ht x hst
  exact
    (WholeLineBUC.pointwise_abs_sub_le_dist
      (wholeLineBUCTrajectoryExtend hT
        (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t)
      (wholeLineBUCTrajectoryExtend hT
        (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s) x).trans
      (htime s hs t ht hst)
/-- Co-moving evaluation preserves a positive power time modulus for the
differentiated physical flux.  The extra spatial displacement is controlled
by the common spatial Holder modulus already available on the window. -/
theorem wholeLineCauchyFluxSourceTrajectory_deriv_coMoving_time_holder_positive_window
    (p : CMParams) {M T a b theta eta : ℝ} (c : ℝ)
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    ∃ q C : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 ≤ C ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        |t - s| ≤ 1 →
        |deriv
              (wholeLineCauchyFluxSourceTrajectory p hM hT
                (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t).1
              (x + c * t) -
            deriv
              (wholeLineCauchyFluxSourceTrajectory p hM hT
                (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s)| ≤
          C * |t - s| ^ q := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let F : ℝ → WholeLineBUC :=
    wholeLineCauchyFluxSourceTrajectory p hM hT U
  have hstripWindow : ∀ z ∈ Set.Icc a b, ∀ x,
      (wholeLineBUCTrajectoryExtend hT U z).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro z hz x
    have hz0 : 0 ≤ z := ha.le.trans hz.1
    have hzT : z ≤ T := hz.2.trans hbT
    let zz : Set.Icc (0 : ℝ) T := ⟨z, hz0, hzT⟩
    have hext : wholeLineBUCTrajectoryExtend hT U z = U zz :=
      wholeLineBUCTrajectoryExtend_eq hT U zz.2
    rw [hext]
    exact hstrip zz x
  rcases wholeLineCauchyFluxSourceTrajectory_deriv_time_holder_positive_window
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
        heta0 heta1 hrel hstrip with
    ⟨alpha, Ct, halpha0, halpha1, hCt, htime⟩
  rcases wholeLineCauchyFluxSourceTrajectory_deriv_holder_positive_window
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
        heta0 heta1 hrel hstripWindow with
    ⟨rho, K, hrho0, hrho1, hK, hspace⟩
  let q : ℝ := min alpha rho
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hqalpha : q ≤ alpha := min_le_left _ _
  have hqrho : q ≤ rho := min_le_right _ _
  have hq1 : q ≤ 1 := hqalpha.trans halpha1
  let C : ℝ := Ct + K * |c| ^ rho
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨q, C, hq0, hq1, hC, ?_⟩
  intro s hs t ht x hdist
  by_cases hts : t = s
  · subst t
    simp [Real.zero_rpow hq0.ne']
  let d : ℝ := |t - s|
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hdpos : 0 < d := by
    dsimp [d]
    exact abs_pos.mpr (sub_ne_zero.mpr hts)
  have hd1 : d ≤ 1 := by simpa [d] using hdist
  have hdalpha : d ^ alpha ≤ d ^ q :=
    Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 hq0.le hqalpha
  have hdrho : d ^ rho ≤ d ^ q :=
    Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 hq0.le hqrho
  have hshift : |(x + c * t) - (x + c * s)| = |c| * d := by
    rw [show (x + c * t) - (x + c * s) = c * (t - s) by ring,
      abs_mul]
  have hspatial :
      |deriv (F s).1 (x + c * t) - deriv (F s).1 (x + c * s)| ≤
        K * |c| ^ rho * d ^ q := by
    calc
      |deriv (F s).1 (x + c * t) - deriv (F s).1 (x + c * s)| ≤
          K * |(x + c * t) - (x + c * s)| ^ rho := by
            simpa [F, U] using hspace s hs (x + c * t) (x + c * s)
      _ = K * (|c| ^ rho * d ^ rho) := by
        rw [hshift, Real.mul_rpow (abs_nonneg c) hd0]
      _ ≤ K * (|c| ^ rho * d ^ q) := by gcongr
      _ = K * |c| ^ rho * d ^ q := by ring
  have htemporal :
      |deriv (F t).1 (x + c * t) - deriv (F s).1 (x + c * t)| ≤
        Ct * d ^ q := by
    calc
      |deriv (F t).1 (x + c * t) - deriv (F s).1 (x + c * t)| ≤
          Ct * |t - s| ^ alpha := by
            simpa [F, U] using htime s hs t ht (x + c * t) hdist
      _ = Ct * d ^ alpha := by rfl
      _ ≤ Ct * d ^ q := mul_le_mul_of_nonneg_left hdalpha hCt
  calc
    |deriv
          (wholeLineCauchyFluxSourceTrajectory p hM hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t).1
          (x + c * t) -
        deriv
          (wholeLineCauchyFluxSourceTrajectory p hM hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
          (x + c * s)| =
        |deriv (F t).1 (x + c * t) - deriv (F s).1 (x + c * s)| := by rfl
    _ ≤ |deriv (F t).1 (x + c * t) - deriv (F s).1 (x + c * t)| +
          |deriv (F s).1 (x + c * t) - deriv (F s).1 (x + c * s)| := by
            rw [show
              deriv (F t).1 (x + c * t) - deriv (F s).1 (x + c * s) =
                (deriv (F t).1 (x + c * t) - deriv (F s).1 (x + c * t)) +
                (deriv (F s).1 (x + c * t) - deriv (F s).1 (x + c * s)) by
                  ring]
            exact abs_add_le _ _
    _ ≤ Ct * d ^ q + K * |c| ^ rho * d ^ q :=
      add_le_add htemporal hspatial
    _ = C * |t - s| ^ q := by
      dsimp [C, d]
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
/-- Moving the observation point at constant speed preserves the canonical
positive-window square-root time modulus. -/
theorem exists_wholeLineCauchyBUCMildFixedPoint_coMoving_time_sqrt_holder_positive_window
    (p : CMParams) {M T a b theta zeta : ℝ} (c : ℝ)
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hrel : zeta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        |t - s| ≤ 1 →
        |(wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t).1
              (x + c * t) -
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s)| ≤
          H * |t - s| ^ (1 / 2 : ℝ) := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  rcases
      exists_wholeLineCauchyBUCMildFixedPoint_time_pointwise_sqrt_holder_positive_window
        p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
          hzeta0 hzeta1 hrel hstrip with
    ⟨Ht, hHt, htime⟩
  have hstripWindow : ∀ s ∈ Set.Icc a b, ∀ x,
      (wholeLineBUCTrajectoryExtend hT U s).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro s hs x
    let zs : Set.Icc (0 : ℝ) T :=
      ⟨s, (ha.trans_le hs.1).le, hs.2.trans hbT⟩
    have hext : wholeLineBUCTrajectoryExtend hT U s = U zs :=
      wholeLineBUCTrajectoryExtend_eq hT U zs.2
    rw [hext]
    exact hstrip zs x
  rcases wholeLineCauchyBUCMildFixedPoint_spatial_deriv_bounded_positive_window
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
        hzeta0 hzeta1 hrel hstripWindow with
    ⟨Bx, hBx, hderiv⟩
  let H : ℝ := Ht + Bx * |c|
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨H, hH, ?_⟩
  intro s hs t ht x hdist
  let d : ℝ := |t - s|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hd1 : d ≤ 1 := by simpa only [d] using hdist
  have hdsqrt : d ≤ d ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    have hs1 : Real.sqrt d ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hd1
    nlinarith [Real.sq_sqrt hd0]
  have htemporal :
      |(wholeLineBUCTrajectoryExtend hT U t).1 (x + c * t) -
          (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * t)| ≤
        Ht * d ^ (1 / 2 : ℝ) := by
    simpa only [U, d] using htime s hs t ht (x + c * t) hdist
  have hsdiff : Differentiable ℝ
      (wholeLineBUCTrajectoryExtend hT U s).1 := by
    intro y
    let zs : Set.Icc (0 : ℝ) T :=
      ⟨s, (ha.trans_le hs.1).le, hs.2.trans hbT⟩
    have hext : wholeLineBUCTrajectoryExtend hT U s = U zs :=
      wholeLineBUCTrajectoryExtend_eq hT U zs.2
    have hy :=
      (wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive
        p hM hT u₀ hsmall zs (ha.trans_le hs.1) y).differentiableAt
    simpa [U, hext] using hy
  have hspatial :
      |(wholeLineBUCTrajectoryExtend hT U s).1 (x + c * t) -
          (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)| ≤
        Bx * |c| * d := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ)
      (f := (wholeLineBUCTrajectoryExtend hT U s).1)
      (C := Bx)
      (fun y _ => hsdiff y)
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact hderiv s hs y)
      convex_univ (Set.mem_univ (x + c * t))
      (Set.mem_univ (x + c * s))
    calc
      |(wholeLineBUCTrajectoryExtend hT U s).1 (x + c * t) -
          (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)| ≤
          Bx * |(x + c * t) - (x + c * s)| := by
            simpa [Real.norm_eq_abs, abs_sub_comm] using hmv
      _ = Bx * |c| * d := by
        rw [show (x + c * t) - (x + c * s) = c * (t - s) by ring,
          abs_mul]
        dsimp only [d]
        ring
  calc
    |(wholeLineBUCTrajectoryExtend hT U t).1 (x + c * t) -
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)| ≤
      |(wholeLineBUCTrajectoryExtend hT U t).1 (x + c * t) -
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * t)| +
      |(wholeLineBUCTrajectoryExtend hT U s).1 (x + c * t) -
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)| := by
          exact abs_sub_le _ _ _
    _ ≤ Ht * d ^ (1 / 2 : ℝ) + Bx * |c| * d :=
      add_le_add htemporal hspatial
    _ ≤ Ht * d ^ (1 / 2 : ℝ) +
        Bx * |c| * d ^ (1 / 2 : ℝ) := by gcongr
    _ = H * |t - s| ^ (1 / 2 : ℝ) := by
      dsimp [H, d]
      ring
/-- On a physical strip the canonical truncated-flux representative is the
genuine co-moving generator forcing. -/
theorem canonicalGeneratorForcingRaw_exp_eq_weighted
    (p : CMParams) {M T eta c s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (Uw Vw : ℝ → ℝ)
    (hstrip : ∀ y,
      (wholeLineBUCTrajectoryExtend hT U s).1 y ∈ Set.Icc (0 : ℝ) M)
    (x : ℝ) :
    let u : ℝ → ℝ → ℝ := fun t y =>
      (wholeLineBUCTrajectoryExtend hT U t).1 y
    let v : ℝ → ℝ → ℝ := fun t => frozenElliptic p (u t)
    Real.exp (eta * x) *
        canonicalGeneratorForcingRaw p c hM hT U Uw Vw s x =
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) Uw Vw s x := by
  dsimp only
  let u : ℝ → ℝ → ℝ := fun t y =>
    (wholeLineBUCTrajectoryExtend hT U t).1 y
  let v : ℝ → ℝ → ℝ := fun t => frozenElliptic p (u t)
  have hfluxEq :
      (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1 =
        wholeLineChemotaxisFlux p (u s) := by
    funext y
    simpa [u, wholeLineCauchyFluxSourceTrajectory] using congrFun
      (wholeLineCauchyTruncatedFlux_eq_of_mem_Icc p hM hstrip) y
  have hcoFlux :
      (fun y => (coMovingPath c u s y) ^ p.m *
          deriv (coMovingPath c v s) y) =
        (fun y => wholeLineChemotaxisFlux p (u s) (y + c * s)) := by
    funext y
    unfold wholeLineChemotaxisFlux coMovingPath
    dsimp only [v]
    rw [deriv_comp_add_const]
  have hdynamic :
      deriv
          (fun y => (coMovingPath c u s y) ^ p.m *
            deriv (coMovingPath c v s) y) x =
        deriv
          (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1
          (x + c * s) := by
    rw [hcoFlux, deriv_comp_add_const, hfluxEq]
  unfold canonicalGeneratorForcingRaw
    weightedGeneratorForcing
  rw [hdynamic]
  rfl
/-- The complete canonical physical forcing has a positive power time
modulus on every compact positive-time window.  Both nonlinear pieces are
produced internally: the chemotaxis term uses the differentiated co-moving
flux modulus, and the reaction term uses the co-moving population modulus
and the committed reaction Lipschitz estimate. -/
theorem exists_canonicalGeneratorForcingRaw_time_holder_positive_window
    (p : CMParams) {M T a b theta zeta : ℝ} (c : ℝ)
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hrel : zeta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (Uw Vw : ℝ → ℝ) :
    ∃ alpha H : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧ 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        |t - s| ≤ 1 →
        |canonicalGeneratorForcingRaw p c hM hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall)
              Uw Vw t x -
            canonicalGeneratorForcingRaw p c hM hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall)
              Uw Vw s x| ≤
          H * |t - s| ^ alpha := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  rcases
      wholeLineCauchyFluxSourceTrajectory_deriv_coMoving_time_holder_positive_window
        p c hM hT ha hab hbT u₀ hsmall htheta0 htheta1
          hzeta0 hzeta1 hrel hstrip with
    ⟨q, Hflux, hq0, hq1, hHflux, hflux⟩
  rcases
      exists_wholeLineCauchyBUCMildFixedPoint_coMoving_time_sqrt_holder_positive_window
        p c hM hT ha hab hbT u₀ hsmall htheta0 htheta1
          hzeta0 hzeta1 hrel hstrip with
    ⟨Hpop, hHpop, hpop⟩
  have hstripWindow : ∀ s ∈ Set.Icc a b, ∀ x,
      (wholeLineBUCTrajectoryExtend hT U s).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro s hs x
    let zs : Set.Icc (0 : ℝ) T :=
      ⟨s, (ha.trans_le hs.1).le, hs.2.trans hbT⟩
    have hext : wholeLineBUCTrajectoryExtend hT U s = U zs :=
      wholeLineBUCTrajectoryExtend_eq hT U zs.2
    rw [hext]
    exact hstrip zs x
  let L : ℝ := reactionLip p.α M
  have hL : 0 ≤ L := reactionLip_nonneg p.hα hM
  let alpha : ℝ := min q (1 / 2 : ℝ)
  have halpha0 : 0 < alpha := by dsimp [alpha]; positivity
  have halpha1 : alpha ≤ 1 :=
    (min_le_left q (1 / 2 : ℝ)).trans hq1
  have halphaq : alpha ≤ q := min_le_left _ _
  have halphahalf : alpha ≤ (1 / 2 : ℝ) := min_le_right _ _
  let H : ℝ := |p.χ| * Hflux + L * Hpop
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨alpha, H, halpha0, halpha1, hH, ?_⟩
  intro s hs t ht x hdist
  let d : ℝ := |t - s|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hd1 : d ≤ 1 := by simpa only [d] using hdist
  have hdq : d ^ q ≤ d ^ alpha :=
    Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 halpha0.le halphaq
  have hdhalf : d ^ (1 / 2 : ℝ) ≤ d ^ alpha :=
    Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 halpha0.le halphahalf
  let Ft : ℝ := deriv
    (wholeLineCauchyFluxSourceTrajectory p hM hT U t).1 (x + c * t)
  let Fs : ℝ := deriv
    (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1 (x + c * s)
  let Rt : ℝ := reactionFun p.α
    ((wholeLineBUCTrajectoryExtend hT U t).1 (x + c * t))
  let Rs : ℝ := reactionFun p.α
    ((wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s))
  have hflux' : |Ft - Fs| ≤ Hflux * d ^ q := by
    simpa only [Ft, Fs, U, d] using hflux s hs t ht x hdist
  have hreactionBase : |Rt - Rs| ≤ L *
      |(wholeLineBUCTrajectoryExtend hT U t).1 (x + c * t) -
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)| := by
    simpa only [Rt, Rs, L] using
      (reaction_increment_abs_le p.hα hM
        (hstripWindow s hs (x + c * s))
        (hstripWindow t ht (x + c * t)))
  have hreaction : |Rt - Rs| ≤ L * Hpop * d ^ (1 / 2 : ℝ) := by
    calc
      |Rt - Rs| ≤ L *
          |(wholeLineBUCTrajectoryExtend hT U t).1 (x + c * t) -
            (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)| :=
        hreactionBase
      _ ≤ L * (Hpop * d ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [U, d] using hpop s hs t ht x hdist) hL
      _ = L * Hpop * d ^ (1 / 2 : ℝ) := by ring
  calc
    |canonicalGeneratorForcingRaw p c hM hT U Uw Vw t x -
        canonicalGeneratorForcingRaw p c hM hT U Uw Vw s x| =
      |(-p.χ) * (Ft - Fs) + (Rt - Rs)| := by
        dsimp only [canonicalGeneratorForcingRaw, Ft, Fs, Rt, Rs]
        ring_nf
    _ ≤ |p.χ| * |Ft - Fs| + |Rt - Rs| := by
      simpa only [abs_mul, abs_neg] using
        abs_add_le ((-p.χ) * (Ft - Fs)) (Rt - Rs)
    _ ≤ |p.χ| * (Hflux * d ^ q) +
        L * Hpop * d ^ (1 / 2 : ℝ) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hflux' (abs_nonneg _)) hreaction
    _ ≤ |p.χ| * (Hflux * d ^ alpha) +
        L * Hpop * d ^ alpha := by gcongr
    _ = H * |t - s| ^ alpha := by
      dsimp [H, d]
      ring
/-- The canonical raw forcing is uniformly bounded on a compact positive
time window.  The only profile-side input is a bound for the stationary
flux derivative; all dynamic bounds are obtained from the canonical BUC
bootstrap. -/
theorem exists_canonicalGeneratorForcingRaw_uniform_bound_positive_window
    (p : CMParams) {M T a b theta zeta FD : ℝ} (c : ℝ)
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hrel : zeta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (Uw Vw : ℝ → ℝ) (hUwM : ∀ x, Uw x ∈ Set.Icc (0 : ℝ) M)
    (hFD : 0 ≤ FD)
    (hwaveFlux : ∀ x,
      |deriv (fun y => Uw y ^ p.m * deriv Vw y) x| ≤ FD) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Set.Icc a b, ∀ x : ℝ,
        |canonicalGeneratorForcingRaw p c hM hT
          (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall)
          Uw Vw s x| ≤ D := by
  let Uc : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  have hstripWindow : ∀ s ∈ Set.Icc a b, ∀ x,
      (wholeLineBUCTrajectoryExtend hT Uc s).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro s hs x
    let zs : Set.Icc (0 : ℝ) T :=
      ⟨s, (ha.trans_le hs.1).le, hs.2.trans hbT⟩
    have hext : wholeLineBUCTrajectoryExtend hT Uc s = Uc zs :=
      wholeLineBUCTrajectoryExtend_eq hT Uc zs.2
    rw [hext]
    exact hstrip zs x
  rcases wholeLineCauchyFluxSourceTrajectory_deriv_holder_positive_window
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
        hzeta0 hzeta1 hrel hstripWindow with
    ⟨rho, Hflux, hrho0, _hrho1, hHflux, hfluxHolder⟩
  let MF : ℝ := M ^ p.m * M ^ p.γ
  have hMF : 0 ≤ MF := by dsimp [MF]; positivity
  let Dflux : ℝ := Hflux + 2 * MF
  have hDflux : 0 ≤ Dflux := by dsimp [Dflux]; positivity
  have hdynamicFlux : ∀ s ∈ Set.Icc a b, ∀ x,
      |deriv (wholeLineCauchyFluxSourceTrajectory p hM hT Uc s).1 x| ≤
        Dflux := by
    intro s hs x
    have hsourceBound : ∀ y,
        |(wholeLineCauchyFluxSourceTrajectory p hM hT Uc s).1 y| ≤ MF := by
      intro y
      exact (WholeLineBUC.abs_apply_le_norm
        (wholeLineCauchyFluxSourceTrajectory p hM hT Uc s) y).trans
        (by
          simpa [MF, wholeLineCauchyFluxSourceTrajectory] using
            wholeLineCauchyTruncatedFluxBUC_norm_le p hM
              (wholeLineBUCTrajectoryExtend hT Uc s))
    have hsourceDiff : ∀ y, DifferentiableAt ℝ
        (wholeLineCauchyFluxSourceTrajectory p hM hT Uc s).1 y := by
      intro y
      let zs : Set.Icc (0 : ℝ) T :=
        ⟨s, (ha.trans_le hs.1).le, hs.2.trans hbT⟩
      have hstripS : ∀ q, (Uc zs).1 q ∈ Set.Icc (0 : ℝ) M := by
        intro q
        exact hstrip zs q
      exact (wholeLineCauchyFluxSourceTrajectory_slice_hasDerivAt_positive
        p hM hT u₀ hsmall zs (ha.trans_le hs.1) hstripS y).differentiableAt
    exact deriv_abs_le_of_bounded_of_deriv_holder hHflux hrho0
      hsourceBound hsourceDiff (hfluxHolder s hs) x
  let R : ℝ := M * (1 + M ^ p.α)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hdynamicReaction : ∀ s ∈ Set.Icc a b, ∀ x,
      |reactionFun p.α
        ((wholeLineBUCTrajectoryExtend hT Uc s).1 x)| ≤ R := by
    intro s hs x
    simpa only [wholeLineLogisticSource, R] using
      wholeLineLogisticSource_abs_le p hM (hstripWindow s hs) x
  have hwaveReaction : ∀ x, |reactionFun p.α (Uw x)| ≤ R := by
    intro x
    simpa only [wholeLineLogisticSource, R] using
      wholeLineLogisticSource_abs_le p hM hUwM x
  let D : ℝ := |p.χ| * (Dflux + FD) + 2 * R
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro s hs x
  let Fc : ℝ := deriv
    (wholeLineCauchyFluxSourceTrajectory p hM hT Uc s).1 (x + c * s)
  let Fw : ℝ := deriv (fun y => Uw y ^ p.m * deriv Vw y) x
  let Rc : ℝ := reactionFun p.α
    ((wholeLineBUCTrajectoryExtend hT Uc s).1 (x + c * s))
  let Rw : ℝ := reactionFun p.α (Uw x)
  have hfluxAbs : |Fc - Fw| ≤ Dflux + FD := by
    calc
      |Fc - Fw| ≤ |Fc| + |Fw| := abs_sub _ _
      _ ≤ Dflux + FD := add_le_add
        (hdynamicFlux s hs (x + c * s)) (hwaveFlux x)
  have hreactionAbs : |Rc - Rw| ≤ 2 * R := by
    calc
      |Rc - Rw| ≤ |Rc| + |Rw| := abs_sub _ _
      _ ≤ R + R := add_le_add
        (hdynamicReaction s hs (x + c * s)) (hwaveReaction x)
      _ = 2 * R := by ring
  calc
    |canonicalGeneratorForcingRaw p c hM hT Uc Uw Vw s x| =
        |(-p.χ) * (Fc - Fw) + (Rc - Rw)| := by
          rfl
    _ ≤ |p.χ| * |Fc - Fw| + |Rc - Rw| := by
      simpa only [abs_mul, abs_neg] using
        abs_add_le ((-p.χ) * (Fc - Fw)) (Rc - Rw)
    _ ≤ |p.χ| * (Dflux + FD) + 2 * R :=
      add_le_add
        (mul_le_mul_of_nonneg_left hfluxAbs (abs_nonneg _)) hreactionAbs
    _ = D := by rfl
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeight_continuous (eta R : ℝ) :
    Continuous (capWeight eta R) := by
  unfold capWeight
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · intro z
    positivity
theorem capWeight_le_full (eta R z : ℝ) :
    capWeight eta R z ≤ Real.exp (2 * eta * z) := by
  unfold capWeight
  apply div_le_self (Real.exp_pos _).le
  nlinarith [Real.exp_pos (2 * eta * (z - R))]
theorem capWeight_mono_R {eta : ℝ} (heta : 0 ≤ eta) (z : ℝ) :
    Monotone (fun R => capWeight eta R z) := by
  intro R₁ R₂ hR
  unfold capWeight
  have hexp : Real.exp (2 * eta * (z - R₂)) ≤
      Real.exp (2 * eta * (z - R₁)) := by
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
theorem capWeight_tendsto_full {eta : ℝ} (heta : 0 < eta) (z : ℝ) :
    Tendsto (fun R => capWeight eta R z) atTop
      (nhds (Real.exp (2 * eta * z))) := by
  have hlinear : Tendsto (fun R : ℝ => 2 * eta * (z - R)) atTop atBot := by
    have hneg : -2 * eta < 0 := by linarith
    have hbase : Tendsto (fun R : ℝ => (-2 * eta) * R + 2 * eta * z)
        atTop atBot :=
      tendsto_atBot_add_const_right _ (2 * eta * z)
        (tendsto_id.const_mul_atTop_of_neg hneg)
    convert hbase using 1
    funext R
    ring
  have hexp : Tendsto (fun R : ℝ => Real.exp (2 * eta * (z - R)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlinear
  have hden : Tendsto
      (fun R : ℝ => 1 + Real.exp (2 * eta * (z - R)))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hexp
  have hnum : Tendsto (fun _ : ℝ => Real.exp (2 * eta * z)) atTop
      (nhds (Real.exp (2 * eta * z))) := tendsto_const_nhds
  unfold capWeight
  have hsimpa := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0); simp only [div_one] at hsimpa ⊢;
  exact hsimpa
theorem capWeight_deriv_eq (eta R z : ℝ) :
    deriv (capWeight eta R) z =
      2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R))) :=
  (capWeight_hasDerivAt eta R z).deriv
/-- Full exponential integrability dominates every fixed logistic cap. -/
theorem capWeight_mul_sq_integrable_of_full
    {eta R : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun z => Real.exp (2 * eta * z) * |w z| ^ 2)) :
    Integrable (fun z => capWeight eta R z * |w z| ^ 2) := by
  refine hfull.mono'
    ((capWeight_continuous eta R).mul (hw.abs.pow 2)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (capWeight_pos eta R z).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (capWeight_le_full eta R z) (sq_nonneg _)
/-- A uniform bound for the elementary cap energies implies integrability of
the full exponential energy. -/
theorem fullWeightedL2_integrable_of_uniform_cap
    {eta C : ℝ} (heta : 0 < eta) {w : ℝ → ℝ} (hw : Continuous w)
    (hcap : ∀ n : ℕ,
      Integrable (fun z => capWeight eta (n : ℝ) z * |w z| ^ 2))
    (hbound : ∀ n : ℕ,
      (∫ z : ℝ, capWeight eta (n : ℝ) z * |w z| ^ 2) ≤ C) :
    Integrable (fun z => Real.exp (2 * eta * z) * |w z| ^ 2) := by
  let G : ℕ → ℝ → ℝ :=
    fun n z => capWeight eta (n : ℝ) z * |w z| ^ 2
  let F : ℝ → ℝ := fun z => Real.exp (2 * eta * z) * |w z| ^ 2
  have hGF : ∀ᵐ z : ℝ ∂volume,
      Tendsto (fun n => G n z) atTop (nhds (F z)) := by
    filter_upwards with z
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have hweight := (capWeight_tendsto_full heta z).comp hnat
    simpa only [G, F, Function.comp_apply, sq_abs] using
      hweight.mul_const (w z ^ 2)
  have hGmeas : ∀ n : ℕ, AEStronglyMeasurable (G n) volume := by
    intro n
    exact ((capWeight_continuous eta (n : ℝ)).mul
      (hw.abs.pow 2)).aestronglyMeasurable
  have hlintegral_le : ∀ n : ℕ,
      (∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) ≤ ENNReal.ofReal C := by
    intro n
    have hnonneg : ∀ z : ℝ, 0 ≤ G n z := fun z =>
      mul_nonneg (capWeight_pos eta (n : ℝ) z).le (sq_nonneg _)
    calc
      (∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) =
          ∫⁻ z : ℝ, ENNReal.ofReal (G n z) ∂volume := by
        apply lintegral_congr
        intro z
        exact Real.enorm_of_nonneg (hnonneg z)
      _ = ENNReal.ofReal (∫ z : ℝ, G n z) :=
        (ofReal_integral_eq_lintegral_ofReal (hcap n)
          (Eventually.of_forall hnonneg)).symm
      _ ≤ ENNReal.ofReal C := by
        apply ENNReal.ofReal_le_ofReal
        simpa [G] using hbound n
  have hliminf_le :
      liminf (fun n => ∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) atTop ≤
        ENNReal.ofReal C :=
    liminf_le_of_frequently_le' (Frequently.of_forall hlintegral_le)
  have hliminf_ne :
      liminf (fun n => ∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) atTop ≠ ⊤ :=
    (lt_of_le_of_lt hliminf_le ENNReal.ofReal_lt_top).ne
  exact MeasureTheory.integrable_of_tendsto hGF hGmeas hliminf_ne
/-- The cap energies converge to the full exponential energy once the latter
is known finite. -/
theorem tentEnergy_mono_limit
    {eta : ℝ} (heta : 0 < eta) {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun z => Real.exp (2 * eta * z) * |w z| ^ 2)) :
    Tendsto
      (fun n : ℕ => ∫ z : ℝ, capWeight eta (n : ℝ) z * |w z| ^ 2)
      atTop
      (nhds (∫ z : ℝ, Real.exp (2 * eta * z) * |w z| ^ 2)) := by
  apply integral_tendsto_of_tendsto_of_monotone
  · intro n
    exact capWeight_mul_sq_integrable_of_full hw hfull
  · exact hfull
  · filter_upwards with z
    intro n m hnm
    exact mul_le_mul_of_nonneg_right
      (capWeight_mono_R heta.le z (Nat.cast_le.mpr hnm)) (sq_nonneg _)
  · filter_upwards with z
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply, sq_abs] using
      ((capWeight_tendsto_full heta z).comp hnat).mul_const
      (w z ^ 2)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedMovingHeat_conjugation_kernel_identity
    {t : ℝ} (ht : 0 < t) (eta c x y : ℝ) :
    Real.exp (eta * x) * heatKernel t (x + c * t - y) =
      weightedMovingHeatGrowth eta c t *
        (weightedMovingHeatMarkovKernel eta c t x y *
          Real.exp (eta * y)) := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hexponent :
      eta * x + -(x + c * t - y) ^ 2 / (4 * t) =
        (eta ^ 2 - c * eta) * t +
          (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t) + eta * y) := by
    field_simp [ht0]
    ring
  unfold weightedMovingHeatGrowth weightedMovingHeatMarkovKernel heatKernel
  calc
    Real.exp (eta * x) *
        (1 / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(x + c * t - y) ^ 2 / (4 * t))) =
        (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp
            (eta * x + -(x + c * t - y) ^ 2 / (4 * t)) := by
      rw [Real.exp_add]
      ring
    _ = (1 / Real.sqrt (4 * Real.pi * t)) *
        Real.exp ((eta ^ 2 - c * eta) * t +
          (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t) +
            eta * y)) := by rw [hexponent]
    _ = Real.exp ((eta ^ 2 - c * eta) * t) *
        (1 / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t)) *
            Real.exp (eta * y)) := by
      rw [Real.exp_add, Real.exp_add]
      ring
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
open Chemotaxis.PDE
open MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Exponentially conjugating the moving modified heat semigroup gives the
weighted moving heat operator, including the semigroup damping factor. -/
theorem exp_mul_movingFrameHeatOp_eq_weightedMovingHeatEta
    {eta c t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    Real.exp (eta * x) *
        movingFrameHeatOp c t f x =
      Real.exp (-t) *
        weightedMovingHeatEta eta c t
          (fun y => Real.exp (eta * y) * f y) x := by
  unfold movingFrameHeatOp wholeLineCauchyHeatOp
    modifiedSemigroup heatSemigroup
    weightedMovingHeatEta
  rw [show Real.exp (eta * x) *
      (Real.exp (-t) *
        ∫ y : ℝ, heatKernel t (x + c * t - y) * f y) =
      Real.exp (-t) *
        (Real.exp (eta * x) *
          ∫ y : ℝ, heatKernel t (x + c * t - y) * f y) by ring]
  congr 1
  conv_lhs => rw [← integral_const_mul]
  conv_rhs => rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hk := weightedMovingHeat_conjugation_kernel_identity ht eta c x y
  calc
    Real.exp (eta * x) * (heatKernel t (x + c * t - y) * f y) =
        (Real.exp (eta * x) * heatKernel t (x + c * t - y)) * f y := by
          ring
    _ = (weightedMovingHeatGrowth eta c t *
        (weightedMovingHeatMarkovKernel eta c t x y *
          Real.exp (eta * y))) * f y := by rw [hk]
    _ = weightedMovingHeatGrowth eta c t *
        (weightedMovingHeatMarkovKernel eta c t x y *
          (Real.exp (eta * y) * f y)) := by ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The cap is increasing in its spatial argument when `eta` is nonnegative. -/
theorem capWeight_monotone_space {eta : ℝ} (heta : 0 ≤ eta) (R : ℝ) :
    Monotone (capWeight eta R) := by
  apply monotone_of_deriv_nonneg
  · intro z
    exact (capWeight_hasDerivAt eta R z).differentiableAt
  · intro z
    rw [capWeight_deriv_eq]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) heta)
        (capWeight_pos eta R z).le)
      (by positivity)
/-- Uniform logarithmic-Lipschitz estimate for the logistic cap. -/
theorem capWeight_le_exp_abs_mul
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeight eta R x ≤
      Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
  rcases le_total x y with hxy | hyx
  · have hmono : capWeight eta R x ≤ capWeight eta R y :=
      capWeight_monotone_space heta R hxy
    have hexp : 1 ≤ Real.exp (2 * eta * |x - y|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) heta) (abs_nonneg _))
    calc
      capWeight eta R x ≤ capWeight eta R y := hmono
      _ ≤ Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
        nlinarith [capWeight_pos eta R y]
  · have hden :
        1 + Real.exp (2 * eta * (y - R)) ≤
          1 + Real.exp (2 * eta * (x - R)) := by
      gcongr
    have hdiv :
        Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (x - R))) ≤
          Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (y - R))) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _)
        (by positivity) hden
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    unfold capWeight
    calc
      Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (x - R))) ≤
        Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (y - R))) := hdiv
      _ = Real.exp (2 * eta * (x - y)) *
          (Real.exp (2 * eta * y) /
            (1 + Real.exp (2 * eta * (y - R)))) := by
        rw [show Real.exp (2 * eta * x) =
            Real.exp (2 * eta * (x - y)) * Real.exp (2 * eta * y) by
          rw [← Real.exp_add]
          congr 1
          ring]
        ring
theorem capWeightSqrt_continuous (eta R : ℝ) :
    Continuous (capWeightSqrt eta R) := by
  unfold capWeightSqrt
  exact (capWeight_continuous eta R).sqrt
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- Strong continuity at the restart endpoint survives the moving spatial
translation. -/
theorem wholeLineCauchyMovingHeatBUCTotalVal_continuousAt_zero
    (c : ℝ) (f : WholeLineBUC) (x : ℝ) :
    ContinuousAt (fun t : ℝ =>
      wholeLineCauchyMovingHeatBUCTotalVal c t f x) 0 := by
  have hpair : ContinuousAt (fun t : ℝ =>
      (wholeLineCauchyHeatBUCTotal t f, x + c * t)) 0 :=
    (wholeLineCauchyHeatBUCTotal_continuousAt_zero f).prodMk
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt)
  have heval : Continuous (fun z : WholeLineBUC × ℝ => z.1.1 z.2) := by
    fun_prop
  exact heval.continuousAt.comp hpair
/-- Two integrations by parts move the modified heat Hessian from the
Gaussian kernel onto a bounded `C2` input. -/
theorem wholeLineCauchyHeatHessOp_eq_heatOp_secondDeriv
    {f : ℝ → ℝ} {t x C D E : ℝ}
    (ht : 0 < t)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f))) :
    wholeLineCauchyHeatHessOp t f x =
      wholeLineCauchyHeatOp t (deriv (deriv f)) x := by
  calc
    wholeLineCauchyHeatHessOp t f x =
        wholeLineCauchyHeatGradOp t (deriv f) x :=
      wholeLineCauchyHeatHessOp_eq_gradOp_deriv
        ht hf hfd hfderiv hfdcont
    _ = wholeLineCauchyHeatOp t (deriv (deriv f)) x :=
      wholeLineCauchyHeatGradOp_eq_heatOp_deriv
        ht hfd hfdd hfdderiv hfddcont
/-- Moving-frame generator with all spatial derivatives transferred to the
input. -/
theorem wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C2
    {c : ℝ} {f : ℝ → ℝ} {t x C D E : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f))) :
    HasDerivAt (fun s : ℝ => wholeLineCauchyMovingHeatOp c s f x)
      (wholeLineCauchyHeatOp t (deriv (deriv f)) (x + c * t) +
        c * wholeLineCauchyHeatOp t (deriv f) (x + c * t) -
        wholeLineCauchyHeatOp t f (x + c * t)) t := by
  refine (wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C1
    ht hC hD hf hfd hfderiv hfdcont).congr_deriv ?_
  rw [wholeLineCauchyHeatHessOp_eq_heatOp_secondDeriv
    ht hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont]
/-- Measurability in the positive lag variable for the moving heat flow. -/
theorem wholeLineCauchyMovingHeatOp_aestronglyMeasurable
    {c x : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable
      (fun t : ℝ => wholeLineCauchyMovingHeatOp c t f x) volume := by
  let J : ℝ × ℝ → ℝ := fun q =>
    Real.exp (-q.1) * heatKernel q.1 (x + c * q.1 - q.2) * f q.2
  have hJ : AEStronglyMeasurable J (volume.prod volume) := by
    have hker : AEStronglyMeasurable
        (fun q : ℝ × ℝ => heatKernel q.1 (x + c * q.1 - q.2))
        (volume.prod volume) := by
      unfold heatKernel
      fun_prop
    exact ((Real.continuous_exp.comp
      (continuous_fst.neg)).aestronglyMeasurable.mul hker) |>.mul
        (hf.comp continuous_snd).aestronglyMeasurable
  have hint : AEStronglyMeasurable
      (fun t : ℝ => ∫ y : ℝ, J (t, y)) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (μ := volume) (ν := volume) (f := J) hJ
  have heq : (fun t : ℝ => wholeLineCauchyMovingHeatOp c t f x) =
      fun t => ∫ y : ℝ, J (t, y) := by
    funext t
    unfold wholeLineCauchyMovingHeatOp wholeLineCauchyHeatOp
      modifiedSemigroup heatSemigroup
    dsimp [J]
    rw [show (fun y : ℝ => Real.exp (-t) *
        heatKernel t (x + c * t - y) * f y) =
      fun y => Real.exp (-t) *
        (heatKernel t (x + c * t - y) * f y) by
          funext y
          ring]
    rw [MeasureTheory.integral_const_mul]
  rw [heq]
  exact hint
/-- A bounded continuous source has an interval-integrable moving heat
history on every finite positive lag interval. -/
theorem wholeLineCauchyMovingHeatOp_intervalIntegrable
    {c t x M : ℝ} {f : ℝ → ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hf : Continuous f) (hfb : ∀ y, |f y| ≤ M) :
    IntervalIntegrable
      (fun r : ℝ => wholeLineCauchyMovingHeatOp c r f x) volume 0 t := by
  apply intervalIntegrable_of_aestronglyMeasurable_of_norm_le ht.le
    (wholeLineCauchyMovingHeatOp_aestronglyMeasurable hf)
  · intro r hr
    rw [Real.norm_eq_abs]
    exact wholeLineCauchyHeatOp_abs_bound_of_nonneg_time hfb hM
      hf.aestronglyMeasurable hr.1 (x + c * r)
/-- If a bounded `C2` profile solves the stationary equation for the moving
generator, differentiation of its moving heat orbit gives minus the moved
source. -/
theorem wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_stationary_balance
    {c : ℝ} {f source : ℝ → ℝ} {t x C D E : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f)))
    (hbalance : ∀ y,
      deriv (deriv f) y + c * deriv f y - f y = -source y) :
    HasDerivAt (fun r : ℝ => wholeLineCauchyMovingHeatOp c r f x)
      (-wholeLineCauchyMovingHeatOp c t source x) t := by
  have hgen := wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C2
    (c := c) (x := x)
    ht hC hD hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont
  apply hgen.congr_deriv
  let z := x + c * t
  have hfdd_meas : AEStronglyMeasurable (deriv (deriv f)) volume :=
    hfddcont.aestronglyMeasurable
  have hfd_meas : AEStronglyMeasurable (deriv f) volume :=
    hfdcont.aestronglyMeasurable
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 (fun y => (hfderiv y).continuousAt)
  have hf_meas : AEStronglyMeasurable f volume := hf_cont.aestronglyMeasurable
  have hcfd : ∀ y, |c * deriv f y| ≤ |c| * D := by
    intro y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfd y) (abs_nonneg c)
  have hcfd_meas : AEStronglyMeasurable (fun y => c * deriv f y) volume :=
    hfd_meas.const_mul c
  have hsum : ∀ y,
      |deriv (deriv f) y + c * deriv f y| ≤ E + |c| * D := by
    intro y
    exact (abs_add_le _ _).trans (add_le_add (hfdd y) (hcfd y))
  have hsum_meas : AEStronglyMeasurable
      (fun y => deriv (deriv f) y + c * deriv f y) volume :=
    hfdd_meas.add hcfd_meas
  have hadd := modifiedSemigroup_add_bounded hfdd hcfd
    hfdd_meas hcfd_meas ht z
  have hsub := modifiedSemigroup_sub_bounded hsum hf
    hsum_meas hf_meas ht z
  have hcmul := modifiedSemigroup_const_mul c (deriv f) t z
  have hpoint : (fun y =>
      deriv (deriv f) y + c * deriv f y - f y) = fun y => -source y := by
    funext y
    exact hbalance y
  unfold wholeLineCauchyMovingHeatOp wholeLineCauchyHeatOp
  rw [← hcmul, ← hadd, ← hsub, hpoint, modifiedSemigroup_neg]
/-- Actual stationary mild identity for the moving generator `dxx+c*dx-I`.
The time integral is written in lag variables, so the only endpoint issue is
the BUC strong continuity of the homogeneous orbit at lag zero. -/
theorem wholeLine_stationary_mild_identity_of_bounded_C2
    {c : ℝ} {f source : ℝ → ℝ} {t x C D E M : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f)))
    (hfunif : UniformContinuous f)
    (hsource_cont : Continuous source)
    (hsource_bound : ∀ y, |source y| ≤ M)
    (hbalance : ∀ y,
      deriv (deriv f) y + c * deriv f y - f y = -source y) :
    f x = wholeLineCauchyMovingHeatOp c t f x +
      ∫ r in (0 : ℝ)..t, wholeLineCauchyMovingHeatOp c r source x := by
  let fBUC : WholeLineBUC := wholeLineBUCOfUniformBound f hfunif C hf
  let path : ℝ → ℝ := fun r => wholeLineCauchyMovingHeatOp c r f x
  let sourcePath : ℝ → ℝ := fun r =>
    wholeLineCauchyMovingHeatOp c r source x
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt path (-sourcePath r) r := by
    intro r hr
    exact wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_stationary_balance
      hr.1 hC hD hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont hbalance
  have hint : IntervalIntegrable (fun r => -sourcePath r) volume 0 t :=
    (wholeLineCauchyMovingHeatOp_intervalIntegrable ht hM
      hsource_cont hsource_bound).neg
  have hzero : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    have htotal : Tendsto
        (fun r : ℝ => wholeLineCauchyMovingHeatBUCTotalVal c r fBUC x)
        (𝓝[>] (0 : ℝ))
        (𝓝 (wholeLineCauchyMovingHeatBUCTotalVal c 0 fBUC x)) :=
      (wholeLineCauchyMovingHeatBUCTotalVal_continuousAt_zero c fBUC x).continuousWithinAt
    have heq : path =ᶠ[𝓝[>] (0 : ℝ)] fun r =>
        wholeLineCauchyMovingHeatBUCTotalVal c r fBUC x := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (wholeLineCauchyMovingHeatBUCTotalVal_of_pos hr fBUC x).symm
    simpa [path, fBUC] using htotal.congr' heq.symm
  have htend : Tendsto path (𝓝[<] t)
      (𝓝 (wholeLineCauchyMovingHeatOp c t f x)) := by
    have hcont : ContinuousAt path t := by
      simpa [path] using
        (wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_stationary_balance
          (x := x) ht hC hD hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont
          hbalance).continuousAt
    exact hcont.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    ht hderiv hint hzero htend
  rw [intervalIntegral.integral_neg] at hftc
  dsimp [path, sourcePath] at hftc
  linarith
/-- Exact stationary balance for the moving generator. -/
theorem wholeLineTravelingWave_movingGenerator_balance
    (p : CMParams) {c x : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) :
    deriv (deriv U) x + c * deriv U x - U x +
      wholeLineTravelingWaveShiftedSource p U V x = 0 := by
  have hode := hTW.ode_U x
  have hiter : iteratedDeriv 2 U = deriv (deriv U) := by
    rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ]
    rw [show 1 = 0 + 1 by norm_num, iteratedDeriv_succ]
    rfl
  rw [hiter] at hode
  change deriv (deriv U) x + c * deriv U x -
      p.χ * deriv (fun y => (U y) ^ p.m * deriv V y) x +
      U x * (1 - (U x) ^ p.α) = 0 at hode
  unfold wholeLineTravelingWaveShiftedSource wholeLineTravelingWaveFlux
    wholeLineCauchyShiftedReaction wholeLineLogisticSource reactionFun
  linear_combination hode
/-- Traveling-wave specialization of the actual stationary mild identity.
The remaining hypotheses are precisely global bounds and continuity of the
second derivative/source needed to justify the whole-line Gaussian FTC; the
stationary equation itself is discharged by `Chemotaxis.Paper1.IsTravelingWave.ode_U`. -/
theorem IsTravelingWave.stationary_mild_identity
    (p : CMParams) {c t x D E M : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (ht : 0 < t) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hsource_cont : Continuous
      (wholeLineTravelingWaveShiftedSource p U V))
    (hsource_bound : ∀ y,
      |wholeLineTravelingWaveShiftedSource p U V y| ≤ M) :
    U x = wholeLineCauchyMovingHeatOp c t U x +
      ∫ r in (0 : ℝ)..t,
        wholeLineCauchyMovingHeatOp c r
          (wholeLineTravelingWaveShiftedSource p U V) x := by
  have hC : 0 ≤ MChi p :=
    le_trans (hbound.pos 0).le (hbound.le_MChi 0)
  apply wholeLine_stationary_mild_identity_of_bounded_C2
    ht hC hD hM (fun y => by
      rw [abs_of_pos (hbound.pos y)]
      exact hbound.le_MChi y)
    hUd hUdd
    (fun y => (hreg.U_diff y).hasDerivAt)
    (fun y => (hreg.deriv_U_diff y).hasDerivAt)
    hreg.deriv_U_cont hUddcont
    (travelingWave_U_uniformContinuous hTW hreg.U_cont)
    hsource_cont hsource_bound
  intro y
  have hbal := wholeLineTravelingWave_movingGenerator_balance
    p hTW (x := y)
  linarith
/-- Moving heat applied to the stationary shifted source splits into the
kernel-gradient flux leg and the shifted reaction leg. -/
theorem wholeLineTravelingWaveShiftedSource_movingHeat_eq
    (p : CMParams) {c t x F D R : ℝ} {U V : ℝ → ℝ}
    (ht : 0 < t)
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ D)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U)) :
    movingFrameHeatOp c t
        (wholeLineTravelingWaveShiftedSource p U V) x =
      (-p.χ) * movingFrameHeatGradOp c t
        (wholeLineTravelingWaveFlux p U V) x +
      movingFrameHeatOp c t
        (wholeLineCauchyShiftedReaction p U) x := by
  let z := x + c * t
  have hscaled : ∀ y,
      |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y| ≤ |p.χ| * D := by
    intro y
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hfluxd y) (abs_nonneg p.χ)
  have hscaled_meas : AEStronglyMeasurable
      (fun y => -p.χ * deriv (wholeLineTravelingWaveFlux p U V) y) volume :=
    hfluxd_cont.aestronglyMeasurable.const_mul (-p.χ)
  have hreact_meas : AEStronglyMeasurable
      (wholeLineCauchyShiftedReaction p U) volume :=
    hreact_cont.aestronglyMeasurable
  have hadd := modifiedSemigroup_add_bounded hscaled hreact
    hscaled_meas hreact_meas ht z
  have hcmul := modifiedSemigroup_const_mul (-p.χ)
    (deriv (wholeLineTravelingWaveFlux p U V)) t z
  have hgrad := wholeLineCauchyHeatGradOp_eq_heatOp_deriv
    (x := z) ht hflux hfluxd hflux_has hfluxd_cont
  unfold movingFrameHeatOp movingFrameHeatGradOp
    wholeLineTravelingWaveShiftedSource wholeLineCauchyHeatOp at *
  rw [hadd, hcmul, ← hgrad]
/-- Stationary traveling-wave mild formula in the same divergence/value
splitting used by the canonical Cauchy restart. -/
theorem IsTravelingWave.stationary_divergence_mild_identity
    (p : CMParams) {c t x D E F FD R : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (ht : 0 < t) (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hR : 0 ≤ R)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 t) :
    U x = movingFrameHeatOp c t U x +
      (-p.χ) * (∫ r in (0 : ℝ)..t,
        movingFrameHeatGradOp c r
          (wholeLineTravelingWaveFlux p U V) x) +
      ∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineCauchyShiftedReaction p U) x := by
  have hsource_cont : Continuous
      (wholeLineTravelingWaveShiftedSource p U V) := by
    unfold wholeLineTravelingWaveShiftedSource
    exact (hfluxd_cont.const_mul (-p.χ)).add hreact_cont
  have hsource_bound : ∀ y,
      |wholeLineTravelingWaveShiftedSource p U V y| ≤ |p.χ| * FD + R := by
    intro y
    unfold wholeLineTravelingWaveShiftedSource
    calc
      |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y +
          wholeLineCauchyShiftedReaction p U y| ≤
        |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y| +
          |wholeLineCauchyShiftedReaction p U y| := abs_add_le _ _
      _ ≤ |p.χ| * FD + R := by
        rw [abs_mul, abs_neg]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hfluxd y) (abs_nonneg p.χ))
          (hreact y)
  have hvalue := IsTravelingWave.stationary_mild_identity p hTW hbound hreg ht hD
    (add_nonneg (mul_nonneg (abs_nonneg p.χ) hFD) hR)
    hUd hUdd hUddcont hsource_cont hsource_bound (x := x)
  have hreact_int : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatOp c r
        (wholeLineCauchyShiftedReaction p U) x) volume 0 t := by
    exact wholeLineCauchyMovingHeatOp_intervalIntegrable
      ht hR hreact_cont hreact
  have hsplit :
      (∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineTravelingWaveShiftedSource p U V) x) =
      (-p.χ) * (∫ r in (0 : ℝ)..t,
        movingFrameHeatGradOp c r
          (wholeLineTravelingWaveFlux p U V) x) +
      ∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineCauchyShiftedReaction p U) x := by
    calc
      _ = ∫ r in (0 : ℝ)..t,
          ((-p.χ) * movingFrameHeatGradOp c r
              (wholeLineTravelingWaveFlux p U V) x +
            movingFrameHeatOp c r
              (wholeLineCauchyShiftedReaction p U) x) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with r hr
        rw [Set.uIoc_of_le ht.le] at hr
        exact wholeLineTravelingWaveShiftedSource_movingHeat_eq
          p hr.1 hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont
      _ = _ := by
        rw [intervalIntegral.integral_add (hgrad_int.const_mul (-p.χ))
          hreact_int, intervalIntegral.integral_const_mul]
  have hvalue' : U x = movingFrameHeatOp c t U x +
      ∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineTravelingWaveShiftedSource p U V) x := by
    simpa [wholeLineCauchyMovingHeatOp, movingFrameHeatOp] using hvalue
  rw [hsplit] at hvalue'
  simpa [add_assoc] using hvalue'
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
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open scoped Nat NNReal ContDiff
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedMovingHeatL2Semigroup_of_pos
    {eta c t : ℝ} (ht : 0 < t) :
    weightedMovingHeatL2Semigroup eta c t =
      weightedMovingHeatL2CLM eta c t ht := by
  simp only [weightedMovingHeatL2Semigroup, dif_pos ht]
/-- The concrete weighted heat integral only depends on the a.e. class of
its datum. -/
theorem weightedMovingHeatEta_congr_ae
    {eta c t : ℝ} {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (x : ℝ) :
    weightedMovingHeatEta eta c t f x =
      weightedMovingHeatEta eta c t g x := by
  unfold weightedMovingHeatEta
  congr 1
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]
theorem WholeLineL2SchurKernelData.toCLM_norm_le
    {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hK : WholeLineL2SchurKernelData L C) : ‖hK.toCLM‖ ≤ C := by
  exact LinearMap.mkContinuous_norm_le _ hK.mass_nonneg hK.toL2Fun_norm_le
theorem weightedMovingHeatL2Generator_of_pos
    {eta c r : ℝ} (hr : 0 < r) :
    weightedMovingHeatL2Generator eta c r =
      weightedMovingHeatGeneratorL2CLM eta c r hr := by
  simp only [weightedMovingHeatL2Generator, dif_pos hr]
/-- Pointwise positive-time derivative of the full weighted moving heat
kernel. -/
theorem weightedMovingHeatFullKernel_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s => weightedMovingHeatFullKernel eta c s z)
      (weightedMovingHeatGeneratorBase eta c t
        (z + (c - 2 * eta) * t)) t := by
  let d : ℝ := c - 2 * eta
  let lam : ℝ := eta ^ 2 - c * eta
  let w : ℝ → ℝ := fun s => z + d * s
  let coeff : ℝ → ℝ := fun s => 1 / Real.sqrt (4 * Real.pi * s)
  let arg : ℝ → ℝ := fun s => -(w s) ^ 2 / (4 * s)
  have hw : HasDerivAt w d t := by
    dsimp [w]
    refine ((hasDerivAt_const t z).add ((hasDerivAt_id t).const_mul d)).congr_deriv ?_
    ring
  have hlin : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    refine ((hasDerivAt_id t).const_mul (4 * Real.pi)).congr_deriv ?_
    ring
  have hlin0 : 4 * Real.pi * t ≠ 0 := by positivity
  have hsqrt := hlin.sqrt hlin0
  have hsqrt0 : Real.sqrt (4 * Real.pi * t) ≠ 0 := by positivity
  have hcoeff0 := (hasDerivAt_const t (1 : ℝ)).div hsqrt hsqrt0
  have hcoeff : HasDerivAt coeff
      (-(1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) t := by
    dsimp [coeff]
    refine hcoeff0.congr_deriv ?_
    have hsquare : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t :=
      Real.sq_sqrt (by positivity)
    have hsquare' : Real.sqrt (t * 4 * Real.pi) ^ 2 = 4 * Real.pi * t := by
      rw [show t * 4 * Real.pi = 4 * Real.pi * t by ring]
      exact hsquare
    rw [hsquare]
    field_simp
    ring
  have hnum := (hw.pow 2).neg
  have hden : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    refine ((hasDerivAt_id t).const_mul 4).congr_deriv ?_
    ring
  have ht4 : 4 * t ≠ 0 := by positivity
  have harg0 := hnum.div hden ht4
  have harg : HasDerivAt arg
      ((w t) ^ 2 / (4 * t ^ 2) - d * (w t) / (2 * t)) t := by
    dsimp [arg]
    refine harg0.congr_deriv ?_
    dsimp [w]
    norm_num
    field_simp [ne_of_gt ht]
    ring
  have hheat0 := hcoeff.mul harg.exp
  have hheat1 := hheat0.congr_of_eventuallyEq (show
      (fun s => heatKernel s (w s)) =ᶠ[nhds t]
        coeff * fun s => Real.exp (arg s) by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rfl)
  have hheat : HasDerivAt (fun s => heatKernel s (w s))
      (heatKernel t (w t) *
        ((w t) ^ 2 / (4 * t ^ 2) - 1 / (2 * t) - d * (w t) / (2 * t))) t := by
    apply hheat1.congr_deriv
    unfold heatKernel
    dsimp [coeff, arg]
    field_simp [ne_of_gt ht]
    ring
  have hgrowth : HasDerivAt (fun s : ℝ => Real.exp (lam * s))
      (lam * Real.exp (lam * t)) t := by
    simpa [Function.comp_def, mul_comm] using
      ((hasDerivAt_id t).const_mul lam).exp
  have hprod := hgrowth.mul hheat
  dsimp [weightedMovingHeatFullKernel, weightedMovingHeatGeneratorBase,
    weightedMovingHeatGrowth]
  apply hprod.congr_deriv
  dsimp [lam, d, w] at hprod ⊢
  rw [Chemotaxis.IntervalNeumannFullKernel.deriv_deriv_heatKernel ht]
  rw [deriv_heatKernel ht]
  field_simp [ne_of_gt ht]
  ring
/-- The scalar full-kernel difference quotients converge to the generator in
`L¹(ℝ)`. -/
theorem weightedMovingHeatFullKernel_slope_error_L1_tendsto_zero
    {eta c t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun s : ℝ => ∫ z : ℝ,
        |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s -
          weightedMovingHeatGeneratorBase eta c t
            (z + (c - 2 * eta) * t)|)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
  rcases weightedMovingHeatFullGenerator_local_integrable_bound
      (eta := eta) (c := c) ht with ⟨C, hC, hbaseInt, hgenBound⟩
  let G : ℝ → ℝ := fun z =>
    weightedMovingHeatGeneratorBase eta c t
      (z + (c - 2 * eta) * t)
  let base : ℝ → ℝ := fun z =>
    C * Real.exp (-(1 / (24 * t)) * z ^ 2)
  let bound : ℝ → ℝ := fun z => 2 * base z
  let F : ℝ → ℝ → ℝ := fun s z =>
    |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s - G z|
  have htball : t ∈ Metric.ball t (t / 2) :=
    Metric.mem_ball_self (half_pos ht)
  have hFmeas : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      AEStronglyMeasurable (F s) volume := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds t (half_pos ht))] with s hs
    have hdist := Metric.mem_ball.mp hs
    rw [Real.dist_eq] at hdist
    have hspos : 0 < s := by linarith [(abs_lt.mp hdist).1]
    have hBs : Continuous (weightedMovingHeatFullKernel eta c s) := by
      unfold weightedMovingHeatFullKernel weightedMovingHeatGrowth heatKernel
      fun_prop
    have hBt : Continuous (weightedMovingHeatFullKernel eta c t) := by
      unfold weightedMovingHeatFullKernel weightedMovingHeatGrowth heatKernel
      fun_prop
    have hG : Continuous G := by
      dsimp [G]
      exact (weightedMovingHeatGeneratorBase_continuous
        (eta := eta) (c := c) ht).comp
          (continuous_id.add continuous_const)
    dsimp [F]
    simp only [slope_def_module, smul_eq_mul]
    exact ((continuous_const.mul (hBs.sub hBt)).sub hG).abs.aestronglyMeasurable
  have hboundEventually : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      ∀ᵐ z ∂volume, ‖F s z‖ ≤ bound z := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds t (half_pos ht)),
      self_mem_nhdsWithin] with s hs hsne
    have hst : s ≠ t := by simpa using hsne
    filter_upwards with z
    have hderiv : ∀ q ∈ Metric.ball t (t / 2),
        HasDerivWithinAt
          (fun a => weightedMovingHeatFullKernel eta c a z)
          (weightedMovingHeatGeneratorBase eta c q
            (z + (c - 2 * eta) * q))
          (Metric.ball t (t / 2)) q := by
      intro q hq
      have hdist := Metric.mem_ball.mp hq
      rw [Real.dist_eq] at hdist
      have hqpos : 0 < q := by linarith [(abs_lt.mp hdist).1]
      exact (weightedMovingHeatFullKernel_hasDerivAt
        (eta := eta) (c := c) hqpos z).hasDerivWithinAt
    have hmvt := (convex_ball t (t / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun a => weightedMovingHeatFullKernel eta c a z)
      (f' := fun q => weightedMovingHeatGeneratorBase eta c q
        (z + (c - 2 * eta) * q))
      (C := base z) hderiv
      (fun q hq => by
        rw [Real.norm_eq_abs]
        exact hgenBound q hq z)
      htball hs
    have hslope :
        ‖slope (fun q => weightedMovingHeatFullKernel eta c q z) t s‖ ≤
          base z := by
      have hapos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv,
        inv_mul_le_iff₀ hapos]
      simpa only [Real.norm_eq_abs, mul_comm] using hmvt
    have hGz : |G z| ≤ base z := by
      dsimp [G, base]
      exact hgenBound t htball z
    dsimp [F, bound]
    rw [abs_abs]
    calc
      |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s - G z| ≤
          |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s| +
            |G z| := abs_sub _ _
      _ ≤ base z + base z := by
        exact add_le_add (by simpa only [Real.norm_eq_abs] using hslope) hGz
      _ = 2 * base z := by ring
  have hboundInt : Integrable bound volume := by
    dsimp [bound, base]
    exact hbaseInt.const_mul 2
  have hlim : ∀ᵐ z ∂volume,
      Tendsto (fun s => F s z) (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    filter_upwards with z
    have hslope := (weightedMovingHeatFullKernel_hasDerivAt
      (eta := eta) (c := c) ht z).tendsto_slope
    have hsub := hslope.sub_const
      (weightedMovingHeatGeneratorBase eta c t
        (z + (c - 2 * eta) * t))
    have habs := hsub.abs
    simpa only [F, G, sub_self, abs_zero] using habs
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := nhdsWithin t ({t}ᶜ))
    (F := F) (f := fun _ : ℝ => (0 : ℝ))
    bound hFmeas hboundEventually hboundInt hlim
  simpa only [F, G, integral_zero] using hDCT
/-- At every positive time, the totalized weighted moving heat family is
differentiable in operator norm and its derivative is the concrete Gaussian
generator. -/
theorem weightedMovingHeatL2Semigroup_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s)
      (weightedMovingHeatL2Generator eta c t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hmass : Tendsto
      (weightedMovingHeatFullKernelSlopeErrorMass eta c t)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    exact (weightedMovingHeatFullKernel_slope_error_L1_tendsto_zero
              (eta := eta) (c := c) ht)
  have hupper : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      ‖slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
          weightedMovingHeatL2Generator eta c t‖ ≤
        weightedMovingHeatFullKernelSlopeErrorMass eta c t s := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds t (half_pos ht))] with s hsball
    have hdist := Metric.mem_ball.mp hsball
    rw [Real.dist_eq] at hdist
    have hs : 0 < s := by
      linarith [(abs_lt.mp hdist).1]
    let hE := weightedMovingHeatSlopeErrorSchurData eta c t s ht hs
    have hEq :
        slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
            weightedMovingHeatL2Generator eta c t = hE.toCLM := by
      simp only [slope_def_module]
      rw [weightedMovingHeatL2Semigroup_of_pos hs,
        weightedMovingHeatL2Semigroup_of_pos ht,
        weightedMovingHeatL2Generator_of_pos ht]
      exact (weightedMovingHeatSlopeErrorSchurData_toCLM_eq ht hs).symm
    rw [hEq]
    exact hE.toCLM_norm_le
  have herr : Tendsto
      (fun s : ℝ =>
        slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
          weightedMovingHeatL2Generator eta c t)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      hupper hmass
  simpa only [sub_add_cancel, zero_add] using
    herr.add_const (weightedMovingHeatL2Generator eta c t)
/-- Evaluation of the operator-norm derivative gives the positive-time
generator law for every whole-line `L²` datum. -/
theorem weightedMovingHeatL2Semigroup_orbit_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    HasDerivAt
      (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s Z)
      (weightedMovingHeatL2Generator eta c t Z) t := by
  simpa using
    (weightedMovingHeatL2Semigroup_hasDerivAt
      (eta := eta) (c := c) ht).clm_apply (hasDerivAt_const t Z)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Topology
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- On every square-integrable measurable field, the total lift is the
canonical lift and hence realizes the field almost everywhere. -/
theorem wholeLineRealL2Total_coe_ae
    (f : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x : ℝ => f x ^ 2) volume) :
    ((wholeLineRealL2Total f : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f := by
  rw [wholeLineRealL2Total, dif_pos ⟨hf_meas, hf_sq⟩]
  exact wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hf_sq
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem wholeLineTranslatedProfileTrajectoryFrom_apply
    {T : ℝ} (hT : 0 ≤ T)
    (U : ℝ → ℝ) (hUunif : UniformContinuous U)
    (M : ℝ) (hUM : ∀ x, |U x| ≤ M) (c a : ℝ)
    (z : Set.Icc (0 : ℝ) T) (x : ℝ) :
    (wholeLineTranslatedProfileTrajectoryFrom hT U hUunif M hUM c a z).1 x =
      U (x - c * (a + z.1)) :=
  rfl
/-- The translated traveling-wave profile is a fixed point of the actual
clamped BUC mild map on every finite restart window.  The source bounds below
are exactly those consumed by the already proved stationary divergence mild
identity; in particular, this statement assumes no weighted spatial
derivative of the Cauchy solution. -/
theorem IsTravelingWave.translatedProfileTrajectoryFrom_isFixedPt
    (p : CMParams) {M T c a D E F FD R : ℝ}
    {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hT : 0 ≤ T) (hMChiM : MChi p ≤ M)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hR : 0 ≤ R)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : ∀ t, 0 < t → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 t) :
    let hUM : ∀ x, |U x| ≤ M := fun x => by
      rw [abs_of_pos (hTW.U_pos x)]
      exact (hbound.le_MChi x).trans hMChiM
    let u₀ := wholeLineTranslatedProfileBUC
      U (travelingWave_U_uniformContinuous hTW hreg.U_cont) M hUM c a
    let W := wholeLineTranslatedProfileTrajectoryFrom hT
      U (travelingWave_U_uniformContinuous hTW hreg.U_cont) M hUM c a
    IsFixedPt (wholeLineCauchyBUCMildMap p
      (zero_le_one.trans
        ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChiM))
      hT u₀) W := by
  dsimp only
  have hM1 : 1 ≤ M :=
    (MChi_ge_one_of_travelingWave hTW hbound).trans hMChiM
  have hM : 0 ≤ M := zero_le_one.trans hM1
  have hUIcc : ∀ x, U x ∈ Set.Icc (0 : ℝ) M := fun x =>
    ⟨(hTW.U_pos x).le, (hbound.le_MChi x).trans hMChiM⟩
  apply wholeLineTranslatedProfileTrajectoryFrom_isFixedPt
    p hM hT U (travelingWave_U_uniformContinuous hTW hreg.U_cont)
      hUIcc c a
  intro t ht x
  have hVEq : V = frozenElliptic p U :=
    IsTravelingWave.V_eq_frozenElliptic_full hTW hbound hreg
  have hstat := IsTravelingWave.stationary_divergence_mild_identity
    p hTW hbound hreg ht hD hFD hR hUd hUdd hUddcont
      hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont
      (hgrad_int t ht x)
  have hsimpa := hstat; simp only [hVEq, neg_mul] at hsimpa ⊢; exact hsimpa
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Away from the totalization seam at lag zero, every orbit of the
totalized weighted heat semigroup is continuous. -/
theorem weightedMovingHeatL2Semigroup_orbit_continuousAt_of_ne_zero
    {eta c r : ℝ} (Z : WholeLineRealL2) (hr : r ≠ 0) :
    ContinuousAt
      (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q Z) r := by
  rcases lt_or_gt_of_ne hr with hrneg | hrpos
  · have hevent : ∀ᶠ q : ℝ in 𝓝 r, q < 0 := Iio_mem_nhds hrneg
    have heq :
        (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q Z) =ᶠ[𝓝 r]
          fun _ => 0 := by
      filter_upwards [hevent] with q hq
      simp only [weightedMovingHeatL2Semigroup, dif_neg (not_lt.mpr hq.le),
        if_neg (ne_of_lt hq), _root_.zero_apply]
    exact continuousAt_const.congr_of_eventuallyEq heq
  · exact (weightedMovingHeatL2Semigroup_orbit_hasDerivAt
      (eta := eta) (c := c) hrpos Z).continuousAt
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Two-term cap-weighted `L²` lift. -/
theorem capWeighted_twoTerm_l2_bounded
    {eta R Cq C0 : ℝ} (hCq : 0 ≤ Cq) (hC0 : 0 ≤ C0)
    {q d out : ℝ → ℝ}
    (hout_cont : Continuous out)
    (hq : Integrable (fun x => capWeight eta R x * |q x| ^ 2))
    (hd : Integrable (fun x => capWeight eta R x * |d x| ^ 2))
    (hpoint : ∀ x, |out x| ≤ Cq * |q x| + C0 * |d x|) :
    Integrable (fun x => (capWeightSqrt eta R x * out x) ^ 2) ∧
      (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) ≤
        2 * Cq ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          2 * C0 ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) := by
  let qw : ℝ → ℝ := fun x => capWeightSqrt eta R x * q x
  let dw : ℝ → ℝ := fun x => capWeightSqrt eta R x * d x
  let ow : ℝ → ℝ := fun x => capWeightSqrt eta R x * out x
  have hqw : Integrable (fun x => qw x ^ 2) := by
    refine hq.congr (Eventually.of_forall fun x => ?_)
    dsimp [qw]
    exact (capWeightSqrt_mul_sq_eq eta R x (q x)).symm
  have hdw : Integrable (fun x => dw x ^ 2) := by
    refine hd.congr (Eventually.of_forall fun x => ?_)
    dsimp [dw]
    exact (capWeightSqrt_mul_sq_eq eta R x (d x)).symm
  have how_cont : Continuous ow := by
    dsimp [ow]
    exact (capWeightSqrt_continuous eta R).mul hout_cont
  have hpoint_w : ∀ x,
      |ow x| ≤ Cq * |qw x| + C0 * |dw x| := by
    intro x
    have hw : 0 ≤ capWeightSqrt eta R x :=
      (capWeightSqrt_pos eta R x).le
    dsimp [ow, qw, dw]
    rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_of_nonneg hw,
      abs_mul, abs_of_nonneg hw]
    calc
      capWeightSqrt eta R x * |out x| ≤
          capWeightSqrt eta R x * (Cq * |q x| + C0 * |d x|) :=
        mul_le_mul_of_nonneg_left (hpoint x) hw
      _ = Cq * (capWeightSqrt eta R x * |q x|) +
          C0 * (capWeightSqrt eta R x * |d x|) := by ring
  have hpoint_sq : ∀ x, ow x ^ 2 ≤
      2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2 := by
    intro x
    have hrhs : 0 ≤ Cq * |qw x| + C0 * |dw x| :=
      add_nonneg (mul_nonneg hCq (abs_nonneg _))
        (mul_nonneg hC0 (abs_nonneg _))
    have hs := (sq_le_sq₀ (abs_nonneg _) hrhs).2 (hpoint_w x)
    calc
      ow x ^ 2 = |ow x| ^ 2 := (sq_abs _).symm
      _ ≤ (Cq * |qw x| + C0 * |dw x|) ^ 2 := hs
      _ ≤ 2 * ((Cq * |qw x|) ^ 2 + (C0 * |dw x|) ^ 2) := add_sq_le
      _ = 2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]
        ring
  have hdom : Integrable (fun x =>
      2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2) :=
    (hqw.const_mul (2 * Cq ^ 2)).add (hdw.const_mul (2 * C0 ^ 2))
  have how : Integrable (fun x => ow x ^ 2) := by
    refine Integrable.mono' hdom (how_cont.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint_sq x
  have hqw_eq : (∫ x : ℝ, qw x ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |q x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x (q x)
  have hdw_eq : (∫ x : ℝ, dw x ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |d x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x (d x)
  refine ⟨by simpa only [ow] using how, ?_⟩
  calc
    (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) =
        ∫ x : ℝ, ow x ^ 2 := by rfl
    _ ≤ ∫ x : ℝ,
        (2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2) :=
      integral_mono how hdom hpoint_sq
    _ = 2 * Cq ^ 2 * (∫ x : ℝ, qw x ^ 2) +
          2 * C0 ^ 2 * (∫ x : ℝ, dw x ^ 2) := by
      rw [integral_add (hqw.const_mul _) (hdw.const_mul _),
        integral_const_mul, integral_const_mul]
    _ = 2 * Cq ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          2 * C0 ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) := by
      rw [hqw_eq, hdw_eq]
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The Bochner history of the weighted moving heat semigroup has the
expected scalar kernel representative.  The endpoint `q = r` is harmless:
inside `Ioc a r` it is removed as a null singleton, so the heat lag is
strictly positive almost everywhere and the interval integral is unchanged.

The local product-integrability premise is precisely the Fubini input on
finite-measure spatial windows; it does not impose a global space-time
`L¹` hypothesis. -/
theorem weightedMovingHeatL2Semigroup_intervalIntegral_coe_ae
    {eta c a r : ℝ} (har : a ≤ r)
    {f : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hFrep : ∀ q ∈ Set.Ioc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hDint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      volume a r)
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ℝ × ℝ => A.indicator
          (weightedMovingHeatEta eta c (r - z.1) (f z.1)) z.2)
        ((volume.restrict (Set.Ioc a r)).prod volume)) :
    ((((∫ q in a..r,
          weightedMovingHeatL2Semigroup eta c (r - q) (F q)) :
        WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ q in a..r,
        weightedMovingHeatEta eta c (r - q) (f q) x) := by
  have hDrep : ∀ᵐ q ∂(volume.restrict (Set.Ioc a r)),
      (((weightedMovingHeatL2Semigroup eta c (r - q) (F q) :
          WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedMovingHeatEta eta c (r - q) (f q)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (Measure.ae_ne volume r).filter_mono ae_restrict_le] with q hq hqr
    have hlag : 0 < r - q := sub_pos.mpr (lt_of_le_of_ne hq.2 hqr)
    rw [weightedMovingHeatL2Semigroup_of_pos hlag]
    exact (weightedMovingHeatL2Fun_coe_ae hlag (F q)).trans
      (Eventually.of_forall fun x =>
        weightedMovingHeatEta_congr_ae (hFrep q hq) x)
  exact wholeLineRealL2_intervalIntegral_coe_ae_of_local_prod_integrable
    har hDint hDrep hlocal
/-- An a.e. pointwise mild restart identity lifts to an equality in
`WholeLineRealL2`.  All representatives and Fubini data are explicit, so
this theorem can be instantiated by the canonical co-moving perturbation
and its exact-weight generator forcing without assuming the generator or a
weighted second derivative. -/
theorem weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise
    {eta c a r : ℝ} (har : a < r)
    {z f : ℝ → ℝ → ℝ}
    {Z F : ℝ → WholeLineRealL2}
    (hZa : (((Z a : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] z a))
    (hZr : (((Z r : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] z r))
    (hFrep : ∀ q ∈ Set.Ioc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hDint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      volume a r)
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun w : ℝ × ℝ => A.indicator
          (weightedMovingHeatEta eta c (r - w.1) (f w.1)) w.2)
        ((volume.restrict (Set.Ioc a r)).prod volume))
    (hpoint : ∀ᵐ x ∂volume,
      z r x = weightedMovingHeatEta eta c (r - a) (z a) x +
        ∫ q in a..r,
          weightedMovingHeatEta eta c (r - q) (f q) x) :
    Z r = weightedMovingHeatL2Semigroup eta c (r - a) (Z a) +
      ∫ q in a..r,
        weightedMovingHeatL2Semigroup eta c (r - q) (F q) := by
  have hlag : 0 < r - a := sub_pos.mpr har
  have hhom :
      (((weightedMovingHeatL2Semigroup eta c (r - a) (Z a) :
          WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedMovingHeatEta eta c (r - a) (z a)) := by
    rw [weightedMovingHeatL2Semigroup_of_pos hlag]
    exact (weightedMovingHeatL2Fun_coe_ae hlag (Z a)).trans
      (Eventually.of_forall fun x =>
        weightedMovingHeatEta_congr_ae hZa x)
  have hduhamel :=
    weightedMovingHeatL2Semigroup_intervalIntegral_coe_ae
      har.le hFrep hDint hlocal
  apply Lp.ext
  filter_upwards [hZr,
    Lp.coeFn_add
      (weightedMovingHeatL2Semigroup eta c (r - a) (Z a))
      (∫ q in a..r,
        weightedMovingHeatL2Semigroup eta c (r - q) (F q)),
    hhom, hduhamel, hpoint] with x hzr hadd hhomx hduhamelx hpointx
  rw [hzr, hadd]
  simp only [Pi.add_apply]
  rw [hhomx, hduhamelx, hpointx]
/-- Canonical-total specialization of the preceding lift.  Exact-weight
square-integrability supplies the endpoint and forcing representatives
internally.  Thus the only evolution premises left visible are the
pointwise mild restart, Bochner integrability of its heat history, and the
local Fubini condition. -/
theorem weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise_total
    {eta c a r : ℝ} (har : a < r)
    {z f : ℝ → ℝ → ℝ}
    (hz_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (z q) volume)
    (hz_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => z q x ^ 2) volume)
    (hf_meas : ∀ q ∈ Set.Ioc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Ioc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hDint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q))) volume a r)
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun w : ℝ × ℝ => A.indicator
          (weightedMovingHeatEta eta c (r - w.1) (f w.1)) w.2)
        ((volume.restrict (Set.Ioc a r)).prod volume))
    (hpoint : ∀ᵐ x ∂volume,
      z r x = weightedMovingHeatEta eta c (r - a) (z a) x +
        ∫ q in a..r,
          weightedMovingHeatEta eta c (r - q) (f q) x) :
    wholeLineRealL2Total (z r) =
      weightedMovingHeatL2Semigroup eta c (r - a)
          (wholeLineRealL2Total (z a)) +
        ∫ q in a..r,
          weightedMovingHeatL2Semigroup eta c (r - q)
            (wholeLineRealL2Total (f q)) := by
  apply weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise
    har
  · exact wholeLineRealL2Total_coe_ae _
      (hz_meas a ⟨le_rfl, har.le⟩)
      (hz_sq a ⟨le_rfl, har.le⟩)
  · exact wholeLineRealL2Total_coe_ae _
      (hz_meas r ⟨har.le, le_rfl⟩)
      (hz_sq r ⟨har.le, le_rfl⟩)
  · intro q hq
    exact wholeLineRealL2Total_coe_ae _ (hf_meas q hq) (hf_sq q hq)
  · exact hDint
  · exact hlocal
  · exact hpoint
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- The norm of the canonical total `L²` realization is the concrete square
integral whenever the scalar representative is measurable and square
integrable. -/
theorem wholeLineRealL2Total_norm_sq_eq_integral
    {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x : ℝ => f x ^ 2) volume) :
    ‖wholeLineRealL2Total f‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
  have hrep := wholeLineRealL2Total_coe_ae f hf_meas hf_sq
  rw [wholeLineRealL2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [hrep] with x hx
  rw [hx]
/-- A uniform square budget for scalar representatives gives a uniform norm
budget for their canonical `L²` realizations. -/
theorem wholeLineRealL2Total_norm_le_sqrt_of_integral_sq_le
    {f : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x : ℝ => f x ^ 2) volume)
    (hf_le : (∫ x : ℝ, f x ^ 2) ≤ C) :
    ‖wholeLineRealL2Total f‖ ≤ Real.sqrt C := by
  have hnorm := wholeLineRealL2Total_norm_sq_eq_integral hf_meas hf_sq
  have hsqrt0 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hsqrt_sq : (Real.sqrt C) ^ 2 = C := Real.sq_sqrt hC
  nlinarith [sq_nonneg (‖wholeLineRealL2Total f‖ - Real.sqrt C),
    norm_nonneg (wholeLineRealL2Total f)]
/-- On a finite nonnegative lag window, the concrete weighted heat growth is
bounded by one explicit exponential constant. -/
theorem weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc
    {eta c H lag : ℝ}
    (hlag : lag ∈ Set.Icc (0 : ℝ) H) :
    weightedMovingHeatGrowth eta c lag ≤
      Real.exp (|eta ^ 2 - c * eta| * H) := by
  unfold weightedMovingHeatGrowth
  apply Real.exp_le_exp.mpr
  calc
    (eta ^ 2 - c * eta) * lag ≤
        |eta ^ 2 - c * eta| * lag := by
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hlag.1
    _ ≤ |eta ^ 2 - c * eta| * H := by
      exact mul_le_mul_of_nonneg_left hlag.2 (abs_nonneg _)
/-- Static exact-weight forcing square bounds and measurability of the heat
history imply its Bochner interval-integrability.  The time-measurability
premise is deliberately stated for the composed heat history: it is the
separate history-section issue, while all norm and integrability estimates
are discharged here from the scalar square budget. -/
theorem weightedMovingHeatL2Semigroup_intervalIntegrable_of_uniform_square_bound
    {eta c a r C : ℝ} (har : a ≤ r) (hC : 0 ≤ C)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q)))
      (volume.restrict (Set.Icc a r))) :
    IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q))) volume a r := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le har]
  apply IntegrableOn.of_bound measure_Icc_lt_top hhist_meas
    (Real.exp (|eta ^ 2 - c * eta| * (r - a)) * Real.sqrt C)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
  have hlag : r - q ∈ Set.Icc (0 : ℝ) (r - a) := by
    constructor <;> linarith [hq.1, hq.2]
  have hsource : ‖wholeLineRealL2Total (f q)‖ ≤ Real.sqrt C :=
    wholeLineRealL2Total_norm_le_sqrt_of_integral_sq_le hC
      (hf_meas q hq) (hf_sq q hq) (hf_le q hq)
  rcases hlag.1.eq_or_lt with hzero | hpos
  · have hzero' : r - q = 0 := hzero.symm
    rw [hzero', weightedMovingHeatL2Semigroup_zero,
      _root_.one_apply_eq_self]
    exact hsource.trans (by
      simpa using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤
            Real.exp (|eta ^ 2 - c * eta| * (r - a)) by
          rw [← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr har))
        (Real.sqrt_nonneg C))
  · calc
      ‖weightedMovingHeatL2Semigroup eta c (r - q)
          (wholeLineRealL2Total (f q))‖ ≤
          weightedMovingHeatGrowth eta c (r - q) *
            ‖wholeLineRealL2Total (f q)‖ :=
        by
          rw [weightedMovingHeatL2Semigroup_of_pos hpos]
          exact weightedMovingHeatL2Fun_norm_le hpos _
      _ ≤ Real.exp (|eta ^ 2 - c * eta| * (r - a)) *
          Real.sqrt C := by
        gcongr
        exact weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc
          hlag
/-- The two measure-theoretic hypotheses required by the pointwise-to-`L²`
restart lift follow together from one uniform exact-weight square budget.
Only time measurability of the `L²` history and joint measurability of its
scalar representative remain explicit. -/
theorem weightedMovingHeat_generatorRestart_data_of_uniform_square_bound
    {eta c a r C : ℝ} (har : a ≤ r) (hC : 0 ≤ C)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q)))
      (volume.restrict (Set.Icc a r)))
    (hjoint : AEStronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatEta eta c (r - z.1) (f z.1) z.2)
      ((volume.restrict (Set.Ioc a r)).prod volume)) :
    IntervalIntegrable
        (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
          (wholeLineRealL2Total (f q))) volume a r ∧
      ∀ A : Set ℝ, MeasurableSet A →
        (volume : Measure ℝ) A < ⊤ →
        Integrable
          (fun z : ℝ × ℝ => A.indicator
            (weightedMovingHeatEta eta c (r - z.1) (f z.1)) z.2)
          ((volume.restrict (Set.Ioc a r)).prod volume) := by
  refine ⟨weightedMovingHeatL2Semigroup_intervalIntegrable_of_uniform_square_bound
      har hC hf_meas hf_sq hf_le hhist_meas, ?_⟩
  intro A hA hAfin
  exact weightedMovingHeatEta_history_local_prod_integrable_of_uniform_square_bound
    har hC hf_meas hf_sq hf_le hjoint A hA hAfin
/-- Fully assembled pointwise-to-`L²` restart lift under a uniform
exact-weight forcing square budget.  This theorem removes both Bochner
integrability and local Fubini from downstream generator-restart proofs. -/
theorem weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise_total_of_uniform_square_bound
    {eta c a r C : ℝ} (har : a < r) (hC : 0 ≤ C)
    {z f : ℝ → ℝ → ℝ}
    (hz_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (z q) volume)
    (hz_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => z q x ^ 2) volume)
    (hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q)))
      (volume.restrict (Set.Icc a r)))
    (hjoint : AEStronglyMeasurable
      (fun w : ℝ × ℝ =>
        weightedMovingHeatEta eta c (r - w.1) (f w.1) w.2)
      ((volume.restrict (Set.Ioc a r)).prod volume))
    (hpoint : ∀ᵐ x ∂volume,
      z r x = weightedMovingHeatEta eta c (r - a) (z a) x +
        ∫ q in a..r,
          weightedMovingHeatEta eta c (r - q) (f q) x) :
    wholeLineRealL2Total (z r) =
      weightedMovingHeatL2Semigroup eta c (r - a)
          (wholeLineRealL2Total (z a)) +
        ∫ q in a..r,
          weightedMovingHeatL2Semigroup eta c (r - q)
            (wholeLineRealL2Total (f q)) := by
  have hdata :=
    weightedMovingHeat_generatorRestart_data_of_uniform_square_bound
      har.le hC hf_meas hf_sq hf_le hhist_meas hjoint
  exact weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise_total
    har hz_meas hz_sq
      (fun q hq => hf_meas q ⟨hq.1.le, hq.2⟩)
      (fun q hq => hf_sq q ⟨hq.1.le, hq.2⟩)
      hdata.1 hdata.2 hpoint
/-- Uniform operator bound for the totalized weighted heat semigroup on a
compact nonnegative lag window. -/
theorem weightedMovingHeatL2Semigroup_norm_apply_le_on_lag_window
    {eta c H lag : ℝ} (hlag : lag ∈ Set.Icc (0 : ℝ) H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Semigroup eta c lag Z‖ ≤
      Real.exp (|eta ^ 2 - c * eta| * H) * ‖Z‖ := by
  rcases hlag.1.eq_or_lt with hzero | hpos
  · have hzero' : lag = 0 := hzero.symm
    rw [hzero', weightedMovingHeatL2Semigroup_zero,
      _root_.one_apply_eq_self]
    have hK : (1 : ℝ) ≤ Real.exp (|eta ^ 2 - c * eta| * H) := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact mul_nonneg (abs_nonneg _) (hlag.1.trans hlag.2)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hK (norm_nonneg Z)
  · calc
      ‖weightedMovingHeatL2Semigroup eta c lag Z‖ ≤
          weightedMovingHeatGrowth eta c lag * ‖Z‖ := by
        rw [weightedMovingHeatL2Semigroup_of_pos hpos]
        exact weightedMovingHeatL2Fun_norm_le hpos Z
      _ ≤ Real.exp (|eta ^ 2 - c * eta| * H) * ‖Z‖ := by
        exact mul_le_mul_of_nonneg_right
          (weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc hlag)
          (norm_nonneg Z)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- A cap-`L²` bound uniform over the concrete BUC Picard iterates passes to
the canonical fixed point by pointwise convergence and Fatou.  No claim that
BUC convergence itself implies weighted `L²` convergence is used. -/
theorem exists_capWeighted_mildFixedPoint_differenceL2_of_picard_uniform
    (p : CMParams) {M T eta R c B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta) (hB : 0 ≤ B)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (W : WholeLineBUCTrajectory T) (z : Set.Icc (0 : ℝ) T)
    (hpicard_sq : ∀ n, Integrable (fun x : ℝ =>
      (capWeightSqrt eta R x *
        ((((wholeLineCauchyBUCMildMap p hM hT u₀)^[n]) W z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1))) ^ 2) volume)
    (hpicard_bound : ∀ n, (∫ x : ℝ,
      (capWeightSqrt eta R x *
        ((((wholeLineCauchyBUCMildMap p hM hT u₀)^[n]) W z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1))) ^ 2) ≤ B ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1))) ∧
      ‖Z‖ ≤ B := by
  have _ := heta
  let Φ := wholeLineCauchyBUCMildMap p hM hT u₀
  let P := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let G : ℕ → ℝ → ℝ := fun n x =>
    capWeightSqrt eta R x *
      (((Φ^[n]) W z).1 (x + c * z.1) - (W z).1 (x + c * z.1))
  let f : ℝ → ℝ := fun x =>
    capWeightSqrt eta R x *
      ((P z).1 (x + c * z.1) - (W z).1 (x + c * z.1))
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) volume := by
    intro n
    exact (((capWeightSqrt_continuous eta R).mul
      (((((Φ^[n]) W z).1.continuous.comp
          (continuous_id.add continuous_const)).sub
        ((W z).1.continuous.comp
          (continuous_id.add continuous_const)))))).aestronglyMeasurable
  have hconv : ∀ x, Tendsto (fun n => G n x) atTop (nhds (f x)) := by
    intro x
    have htraj : Tendsto (fun n => (Φ^[n]) W) atTop (nhds P) := by
      simpa only [Φ, P, wholeLineCauchyBUCMildFixedPoint] using
        (wholeLineCauchyBUCMildMap_contracting
          p hM hT u₀ hsmall).tendsto_iterate_fixedPoint W
    have hslice : Tendsto (fun n => ((Φ^[n]) W) z) atTop (nhds (P z)) :=
      (ContinuousEvalConst.continuous_eval_const z).continuousAt.tendsto.comp
        htraj
    have hpoint : Tendsto
        (fun n => (((Φ^[n]) W z).1 (x + c * z.1))) atTop
        (nhds ((P z).1 (x + c * z.1))) :=
      (wholeLineBUCEvalCLM
        (x + c * z.1)).continuous.continuousAt.tendsto.comp
        hslice
    exact (tendsto_const_nhds.mul
      (hpoint.sub tendsto_const_nhds))
  have hfatou := integrable_sq_of_pointwise_tendsto_of_uniform_integral_le
    hG_meas (by simpa only [G] using hpicard_sq)
      (by simpa only [G] using hpicard_bound) hconv
  have hf_meas : AEStronglyMeasurable f volume := by
    exact (((capWeightSqrt_continuous eta R).mul
      ((((P z).1.continuous.comp
          (continuous_id.add continuous_const)).sub
        ((W z).1.continuous.comp
          (continuous_id.add continuous_const)))))).aestronglyMeasurable
  let Z := wholeLineRealL2OfSqIntegrable f hf_meas hfatou.1
  refine ⟨Z, wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hfatou.1, ?_⟩
  have hnormsq : ‖Z‖ ^ 2 = ∫ x : ℝ, f x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq f hf_meas hfatou.1
  have hsq : ‖Z‖ ^ 2 ≤ B ^ 2 := hnormsq.le.trans hfatou.2
  dsimp only [f, P] at *
  nlinarith [norm_nonneg Z]
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Shifting an exact cap-weighted `L²` profile costs only the uniform
exponential ratio factor.  This estimate is independent of the cap radius. -/
theorem capWeight_shift_sq_integrable_and_integral_le
    {eta R d : ℝ} (heta : 0 ≤ eta) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hint : Integrable (fun x : ℝ =>
      capWeight eta R x * |f x| ^ 2)) :
    Integrable (fun x : ℝ =>
        capWeight eta R x * |f (x + d)| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |f (x + d)| ^ 2) ≤
        Real.exp (2 * eta * |d|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
  let base : ℝ → ℝ := fun x => capWeight eta R x * |f x| ^ 2
  let shiftedWeight : ℝ → ℝ := fun y =>
    capWeight eta R (y - d) * |f y| ^ 2
  let major : ℝ → ℝ := fun y =>
    Real.exp (2 * eta * |d|) * base y
  have hpoint : ∀ y, shiftedWeight y ≤ major y := by
    intro y
    have hcap := capWeight_le_exp_abs_mul heta R (y - d) y
    have habs : |(y - d) - y| = |d| := by
      rw [show (y - d) - y = -d by ring, abs_neg]
    rw [habs] at hcap
    dsimp only [shiftedWeight, major, base]
    calc
      capWeight eta R (y - d) * |f y| ^ 2 ≤
          (Real.exp (2 * eta * |d|) * capWeight eta R y) *
            |f y| ^ 2 :=
        mul_le_mul_of_nonneg_right hcap (sq_nonneg _)
      _ = Real.exp (2 * eta * |d|) *
          (capWeight eta R y * |f y| ^ 2) := by ring
  have hmajor : Integrable major := by
    simpa only [major, base] using
      hint.const_mul (Real.exp (2 * eta * |d|))
  have hshiftedMeas : AEStronglyMeasurable shiftedWeight volume := by
    dsimp only [shiftedWeight]
    exact (((capWeight_continuous eta R).comp
      (continuous_id.sub continuous_const)).mul
        (hf.abs.pow 2)).aestronglyMeasurable
  have hshifted : Integrable shiftedWeight := by
    refine Integrable.mono' hmajor hshiftedMeas ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (capWeight_pos eta R (y - d)).le (sq_nonneg _))]
      exact hpoint y
  have htarget : Integrable (fun x : ℝ =>
      capWeight eta R x * |f (x + d)| ^ 2) := by
    have hcomp := hshifted.comp_add_right d
    simpa only [shiftedWeight, add_sub_cancel_right] using hcomp
  refine ⟨htarget, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x * |f (x + d)| ^ 2) =
        ∫ y : ℝ, shiftedWeight y := by
      have htrans := integral_add_right_eq_self (μ := volume) shiftedWeight d
      simpa only [shiftedWeight, add_sub_cancel_right] using htrans
    _ ≤ ∫ y : ℝ, major y := integral_mono hshifted hmajor hpoint
    _ = Real.exp (2 * eta * |d|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
      rw [integral_const_mul]
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeight_spatialDifferenceQuotient_integrable_of_value
    {eta R h : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hvalue : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2)) :
    Integrable (fun x : ℝ =>
        capWeight eta R x * |spatialDifferenceQuotient h w x| ^ 2) ∧
      (∫ x : ℝ,
          capWeight eta R x * |spatialDifferenceQuotient h w x| ^ 2) ≤
        2 * |h⁻¹| ^ 2 *
          (Real.exp (2 * eta * |h|) + 1) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
  have _ := hh
  have hshift := capWeight_shift_sq_integrable_and_integral_le
    (eta := eta) (R := R) (d := h) heta hw hvalue
  let q : ℝ → ℝ := fun x => w (x + h)
  let d : ℝ → ℝ := w
  let out : ℝ → ℝ := spatialDifferenceQuotient h w
  have hhinv : 0 ≤ |h⁻¹| := abs_nonneg _
  have hout_cont : Continuous out := by
    dsimp [out, spatialDifferenceQuotient]
    exact ((hw.comp (continuous_id.add continuous_const)).sub hw).div_const h
  have hpoint : ∀ x, |out x| ≤ |h⁻¹| * |q x| + |h⁻¹| * |d x| := by
    intro x
    dsimp [out, q, d, spatialDifferenceQuotient]
    rw [div_eq_mul_inv, abs_mul]
    calc
      |w (x + h) - w x| * |h⁻¹| ≤
          (|w (x + h)| + |w x|) * |h⁻¹| :=
        mul_le_mul_of_nonneg_right (abs_sub _ _ ) (abs_nonneg _)
      _ = |h⁻¹| * |w (x + h)| + |h⁻¹| * |w x| := by ring
  have hcore := capWeighted_twoTerm_l2_bounded
    (eta := eta) (R := R) hhinv hhinv hout_cont
    (by simpa only [q] using hshift.1)
    (by simpa only [d] using hvalue) hpoint
  have hout : Integrable (fun x : ℝ =>
      capWeight eta R x * |spatialDifferenceQuotient h w x| ^ 2) := by
    refine hcore.1.congr (Eventually.of_forall fun x => ?_)
    exact capWeightSqrt_mul_sq_eq eta R x
      (spatialDifferenceQuotient h w x)
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x *
        |spatialDifferenceQuotient h w x| ^ 2) =
        ∫ x : ℝ,
          (capWeightSqrt eta R x * spatialDifferenceQuotient h w x) ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        (capWeightSqrt_mul_sq_eq eta R x
          (spatialDifferenceQuotient h w x)).symm
    _ ≤ 2 * |h⁻¹| ^ 2 *
          (∫ x : ℝ, capWeight eta R x * |w (x + h)| ^ 2) +
        2 * |h⁻¹| ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
      simpa only [out, q, d] using hcore.2
    _ ≤ 2 * |h⁻¹| ^ 2 *
          (Real.exp (2 * eta * |h|) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2) +
        2 * |h⁻¹| ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hshift.2
          (mul_nonneg (by norm_num) (sq_nonneg _))) le_rfl
    _ = 2 * |h⁻¹| ^ 2 *
          (Real.exp (2 * eta * |h|) + 1) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- A positive-lag heat orbit remains continuous when its datum varies
continuously. -/
theorem weightedMovingHeatL2Semigroup_variableDatum_continuousAt_of_pos
    {eta c tau q0 : ℝ} (hpos : 0 < tau - q0)
    {F : ℝ → WholeLineRealL2} (hF : ContinuousAt F q0) :
    ContinuousAt
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (F q))
      q0 := by
  let r0 : ℝ := tau - q0
  let l : ℝ := r0 / 2
  let R : ℝ := 2 * r0
  let C : ℝ := Real.exp (|eta ^ 2 - c * eta| * R)
  let D : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Semigroup eta c (tau - q) (F q - F q0)
  have hr0 : 0 < r0 := by simpa only [r0] using hpos
  have hl : 0 < l := by dsimp only [l]; linarith
  have hR : 0 ≤ R := by dsimp only [R]; linarith
  have hlag : Tendsto (fun q : ℝ => tau - q) (𝓝 q0) (𝓝 r0) := by
    exact continuousAt_const.sub continuousAt_id
  have hnear : ∀ᶠ q : ℝ in 𝓝 q0, tau - q ∈ Set.Ioo l R :=
    hlag (Ioo_mem_nhds (by dsimp only [l]; linarith)
      (by dsimp only [R]; linarith))
  have hdiff : Tendsto (fun q : ℝ => F q - F q0) (𝓝 q0) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => F q0) (𝓝 q0) (𝓝 (F q0)) :=
      tendsto_const_nhds
    have hraw : Tendsto (fun q : ℝ => F q - F q0) (𝓝 q0)
        (𝓝 (F q0 - F q0)) := hF.sub hconst
    simpa only [sub_self] using hraw
  have hdiff_norm : Tendsto (fun q : ℝ => ‖F q - F q0‖)
      (𝓝 q0) (𝓝 0) := by
    simpa only [norm_zero] using hdiff.norm
  have hmajor : Tendsto (fun q : ℝ => C * ‖F q - F q0‖)
      (𝓝 q0) (𝓝 0) := by
    simpa only [mul_zero] using hdiff_norm.const_mul C
  have hD0 : Tendsto D (𝓝 q0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg (D q)) ?_
      hmajor
    filter_upwards [hnear] with q hq
    have hlagIcc : tau - q ∈ Set.Icc (0 : ℝ) R :=
      ⟨hl.le.trans hq.1.le, hq.2.le⟩
    exact
      (weightedMovingHeatL2Semigroup_norm_apply_le_on_lag_window
        (eta := eta) (c := c) hlagIcc (F q - F q0)).trans_eq rfl
  have hfixed : ContinuousAt
      (fun q : ℝ => weightedMovingHeatL2Semigroup eta c (tau - q) (F q0))
      q0 := by
    have horbit :=
      (weightedMovingHeatL2Semigroup_orbit_continuousAt_of_ne_zero
        (eta := eta) (c := c) (F q0) hr0.ne').tendsto.comp hlag
    exact horbit
  have hsum := hD0.add hfixed
  have hsimpa := hsum; simp only [D, map_sub, sub_add_cancel, zero_add] at hsimpa ⊢; exact hsimpa
/-- A continuous forcing gives a continuous terminal heat history before
the terminal slice. -/
theorem weightedMovingHeatL2Semigroup_terminal_history_continuousOn_Iio
    {eta c tau : ℝ} {F : ℝ → WholeLineRealL2} (hF : Continuous F) :
    ContinuousOn
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (F q))
      (Set.Iio tau) := by
  intro q hq
  exact
    (weightedMovingHeatL2Semigroup_variableDatum_continuousAt_of_pos
      (eta := eta) (c := c) (sub_pos.mpr hq) hF.continuousAt).continuousWithinAt
/-- The terminal heat history of a continuous forcing is strongly
measurable.  Its sole totalization seam is a null singleton. -/
theorem weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable
    {eta c tau : ℝ} {F : ℝ → WholeLineRealL2} (hF : Continuous F) :
    AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (F q))
      volume := by
  let G : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Semigroup eta c (tau - q) (F q)
  have hGlt : AEStronglyMeasurable G (volume.restrict (Set.Iio tau)) :=
    (weightedMovingHeatL2Semigroup_terminal_history_continuousOn_Iio
      (eta := eta) (c := c) (tau := tau) hF).aestronglyMeasurable
        measurableSet_Iio
  have hind : AEStronglyMeasurable ((Set.Iio tau).indicator G) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 hGlt
  refine hind.congr ?_
  filter_upwards [Measure.ae_ne volume tau] with q hq
  by_cases hlt : q < tau
  · simp [Set.indicator, hlt, G]
  · have hgt : tau < q := lt_of_le_of_ne (le_of_not_gt hlt) hq.symm
    have hlag : tau - q < 0 := sub_neg.mpr hgt
    simp [Set.indicator, hlt, G, weightedMovingHeatL2Semigroup,
      not_lt.mpr hlag.le, hlag.ne]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- A strongly measurable `L²` datum trajectory has a strongly measurable
terminal weighted-heat history on every compact time interval. -/
theorem weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_stronglyMeasurable
    {eta c tau a r : ℝ} {G : ℝ → WholeLineRealL2}
    (hG : StronglyMeasurable G) :
    AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (G q))
      (volume.restrict (Set.Icc a r)) := by
  induction G, hG using StronglyMeasurable.induction with
  | ind Z hs =>
      have hbase : AEStronglyMeasurable
          (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) Z)
          (volume.restrict (Set.Icc a r)) :=
        (weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable
          (eta := eta) (c := c) (tau := tau)
          (F := fun _ : ℝ => Z) continuous_const).mono_measure
            Measure.restrict_le_self
      have hind := hbase.indicator hs
      exact hind.congr (Eventually.of_forall fun q => by
        simp only [Set.indicator]
        split
        · rfl
        · exact (map_zero
            (weightedMovingHeatL2Semigroup eta c (tau - q))).symm)
  | add hF hG hFG hdis ihF ihG =>
      exact (ihF.add ihG).congr (Eventually.of_forall fun q => by
        simp only [Pi.add_apply, map_add])
  | lim hF hG ih hlim =>
      apply aestronglyMeasurable_of_tendsto_ae atTop ih
      exact Eventually.of_forall fun q => by
        exact Filter.Tendsto.comp
                  ((weightedMovingHeatL2Semigroup eta c (tau - q)).continuous.tendsto
                    _) (hlim q)
/-- An almost-everywhere strongly measurable `L²` datum trajectory has a
measurable terminal weighted-heat history.  This is the continuity-free
history interface used by bounded restart arguments. -/
theorem weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_aestronglyMeasurable
    {eta c tau a r : ℝ} {G : ℝ → WholeLineRealL2}
    (hG : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (G q))
      (volume.restrict (Set.Icc a r)) := by
  let Gm : ℝ → WholeLineRealL2 := hG.mk G
  have hm : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (Gm q))
      (volume.restrict (Set.Icc a r)) :=
    weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_stronglyMeasurable
      (eta := eta) (c := c) (tau := tau) (a := a) (r := r)
      hG.stronglyMeasurable_mk
  apply hm.congr
  filter_upwards [hG.ae_eq_mk.filter_mono ae_restrict_le]
    with q hq
  rw [show Gm q = G q by simpa only [Gm] using hq.symm]
/-- Joint measurability of a scalar source gives strong measurability of its
weighted-heat history.  This is the scalar product-space companion to the
preceding Hilbert-valued history theorem. -/
theorem weightedMovingHeatEta_history_stronglyMeasurable_of_joint_measurable_bounded
    {eta c tau : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    StronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatEta eta c (tau - z.1) (f z.1) z.2) := by
  let raw : (ℝ × ℝ) × ℝ → ℝ := fun z =>
    weightedMovingHeatMarkovKernel eta c (tau - z.1.1) z.1.2 z.2 *
      f z.1.1 z.2
  have hraw : StronglyMeasurable raw := by
    apply Measurable.stronglyMeasurable
    dsimp only [raw, weightedMovingHeatMarkovKernel, heatKernel]
    fun_prop
  have hint : StronglyMeasurable
      (fun z : ℝ × ℝ => ∫ y : ℝ, raw (z, y)) :=
    hraw.integral_prod_right'
  have hgrowth : Continuous (fun z : ℝ × ℝ =>
      weightedMovingHeatGrowth eta c (tau - z.1)) := by
    dsimp only [weightedMovingHeatGrowth]
    fun_prop
  have hprod := hgrowth.stronglyMeasurable.mul hint
  exact hprod
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- An exact cap-weighted value bound and quotient bound assemble into an
honest `L²` representative of the conjugated raw quotient. -/
theorem exists_capWeighted_rawSpatialDifferenceQuotientL2
    {eta R h B0 B1 : ℝ}
    (heta : 0 ≤ eta) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hvalue : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2))
    (hvalue_bound : (∫ x : ℝ,
      capWeight eta R x * |w x| ^ 2) ≤ B0 ^ 2)
    (hquot : Integrable (fun x : ℝ => capWeight eta R x *
      |spatialDifferenceQuotient h w x| ^ 2))
    (hquot_bound : (∫ x : ℝ, capWeight eta R x *
      |spatialDifferenceQuotient h w x| ^ 2) ≤ B1 ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        (eta * w x + spatialDifferenceQuotient h w x)) ∧
      ‖Z‖ ≤ eta * B0 + B1 := by
  let g0 : ℝ → ℝ := fun x => capWeightSqrt eta R x * w x
  let g1 : ℝ → ℝ := fun x => capWeightSqrt eta R x *
    spatialDifferenceQuotient h w x
  have hg0_cont : Continuous g0 := by
    exact (capWeightSqrt_continuous eta R).mul hw
  have hq_cont : Continuous (spatialDifferenceQuotient h w) := by
    unfold spatialDifferenceQuotient
    exact ((hw.comp (continuous_id.add continuous_const)).sub hw).div_const h
  have hg1_cont : Continuous g1 :=
    (capWeightSqrt_continuous eta R).mul hq_cont
  have hg0_sq : Integrable (fun x : ℝ => g0 x ^ 2) := by
    refine hvalue.congr (Eventually.of_forall fun x => ?_)
    exact (capWeightSqrt_mul_sq_eq eta R x (w x)).symm
  have hg1_sq : Integrable (fun x : ℝ => g1 x ^ 2) := by
    refine hquot.congr (Eventually.of_forall fun x => ?_)
    exact (capWeightSqrt_mul_sq_eq eta R x
      (spatialDifferenceQuotient h w x)).symm
  let Z0 : WholeLineRealL2 := wholeLineRealL2OfSqIntegrable
    g0 hg0_cont.aestronglyMeasurable hg0_sq
  let Z1 : WholeLineRealL2 := wholeLineRealL2OfSqIntegrable
    g1 hg1_cont.aestronglyMeasurable hg1_sq
  have hZ0_rep : ((Z0 : ℝ → ℝ) =ᵐ[volume] g0) :=
    wholeLineRealL2OfSqIntegrable_coe_ae
      g0 hg0_cont.aestronglyMeasurable hg0_sq
  have hZ1_rep : ((Z1 : ℝ → ℝ) =ᵐ[volume] g1) :=
    wholeLineRealL2OfSqIntegrable_coe_ae
      g1 hg1_cont.aestronglyMeasurable hg1_sq
  have hZ0_norm_sq : ‖Z0‖ ^ 2 = ∫ x : ℝ, g0 x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq
      g0 hg0_cont.aestronglyMeasurable hg0_sq
  have hZ1_norm_sq : ‖Z1‖ ^ 2 = ∫ x : ℝ, g1 x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq
      g1 hg1_cont.aestronglyMeasurable hg1_sq
  have hZ0_norm : ‖Z0‖ ≤ B0 := by
    apply (sq_le_sq₀ (norm_nonneg Z0) hB0).mp
    rw [hZ0_norm_sq]
    calc
      (∫ x : ℝ, g0 x ^ 2) =
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          capWeightSqrt_mul_sq_eq eta R x (w x)
      _ ≤ B0 ^ 2 := hvalue_bound
  have hZ1_norm : ‖Z1‖ ≤ B1 := by
    apply (sq_le_sq₀ (norm_nonneg Z1) hB1).mp
    rw [hZ1_norm_sq]
    calc
      (∫ x : ℝ, g1 x ^ 2) =
          ∫ x : ℝ, capWeight eta R x *
            |spatialDifferenceQuotient h w x| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          capWeightSqrt_mul_sq_eq eta R x
            (spatialDifferenceQuotient h w x)
      _ ≤ B1 ^ 2 := hquot_bound
  let Z : WholeLineRealL2 := eta • Z0 + Z1
  refine ⟨Z, ?_, ?_⟩
  · have hsmul : (((eta • Z0 : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => eta * Z0 x) := by
      exact Lp.coeFn_smul eta Z0
    have hadd : ((Z : ℝ → ℝ) =ᵐ[volume]
        fun x => (eta • Z0) x + Z1 x) := by
      exact Lp.coeFn_add (eta • Z0) Z1
    filter_upwards [hsmul, hadd, hZ0_rep, hZ1_rep]
      with x hsmulx haddx h0 h1
    rw [haddx, hsmulx, h0, h1]
    dsimp only [g0, g1]
    ring
  · calc
      ‖Z‖ ≤ ‖eta • Z0‖ + ‖Z1‖ := by
        simpa only [Z] using norm_add_le (eta • Z0) Z1
      _ = eta * ‖Z0‖ + ‖Z1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg heta]
      _ ≤ eta * B0 + B1 :=
        add_le_add (mul_le_mul_of_nonneg_left hZ0_norm heta) hZ1_norm
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- An `L²` representative of a cap-weighted difference recovers both
the raw weighted-square integrability and its scalar energy bound. -/
theorem capEnergy_of_wholeLineRealL2_rep
    {eta R B : ℝ} {d : ℝ → ℝ} (hB : 0 ≤ B)
    (Z : WholeLineRealL2)
    (hrep : ((Z : ℝ → ℝ) =ᵐ[volume]
      fun x => capWeightSqrt eta R x * d x))
    (hZnorm : ‖Z‖ ≤ B) :
    Integrable (fun x : ℝ => capWeight eta R x * |d x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) ≤ B ^ 2 := by
  have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
  have hcap : Integrable (fun x : ℝ =>
      (capWeightSqrt eta R x * d x) ^ 2) volume := by
    refine hZsq.congr ?_
    filter_upwards [hrep] with x hx
    rw [hx]
  have hweighted : Integrable (fun x : ℝ =>
      capWeight eta R x * |d x| ^ 2) volume := by
    refine hcap.congr (ae_of_all _ ?_)
    intro x
    exact capWeightSqrt_mul_sq_eq eta R x (d x)
  refine ⟨hweighted, ?_⟩
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq Z Z hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  have heq : (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) = ‖Z‖ ^ 2 := by
    rw [← hinner]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      simpa only [pow_two] using
        (capWeightSqrt_mul_sq_eq eta R x (d x)).symm)
  rw [heq]
  exact (sq_le_sq₀ (norm_nonneg Z) hB).2 hZnorm
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- A cap-weighted value bound produces an honest `L²` representative of the
conjugated raw spatial quotient at every fixed nonzero step.  The displayed
constant may depend on the step, but is independent of the cap radius. -/
theorem exists_capWeighted_rawSpatialDifferenceQuotientL2_of_value
    {eta R h B0 : ℝ}
    (heta : 0 ≤ eta) (hh : h ≠ 0) (hB0 : 0 ≤ B0)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hvalue : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2))
    (hvalue_bound : (∫ x : ℝ,
      capWeight eta R x * |w x| ^ 2) ≤ B0 ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        (eta * w x + spatialDifferenceQuotient h w x)) ∧
      ‖Z‖ ≤ eta * B0 +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * B0 := by
  let C : ℝ :=
    2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)
  let B1 : ℝ := Real.sqrt C * B0
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hB1 : 0 ≤ B1 :=
    mul_nonneg (Real.sqrt_nonneg C) hB0
  have hquot := capWeight_spatialDifferenceQuotient_integrable_of_value
    heta hh hw hvalue
  have hquot_bound :
      (∫ x : ℝ, capWeight eta R x *
        |spatialDifferenceQuotient h w x| ^ 2) ≤ B1 ^ 2 := by
    calc
      (∫ x : ℝ, capWeight eta R x *
          |spatialDifferenceQuotient h w x| ^ 2) ≤
          C * ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
            simpa only [C] using hquot.2
      _ ≤ C * B0 ^ 2 :=
        mul_le_mul_of_nonneg_left hvalue_bound hC
      _ = B1 ^ 2 := by
        dsimp only [B1]
        rw [mul_pow, Real.sq_sqrt hC]
  simpa only [B1, C] using
    exists_capWeighted_rawSpatialDifferenceQuotientL2
      heta hB0 hB1 hw hvalue hvalue_bound hquot.1 hquot_bound
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- The positive-gap Gamma mass of the common cap kernel tends to zero as
the artificial time-damping rate tends to infinity. -/
theorem tendsto_capMildDampedKernelMass_atTop_zero
    (C : ℝ) :
    Tendsto
      (fun lambda : ℝ =>
        Chemotaxis.PDE.restartedKernelMassPositive C (1 / 2 : ℝ) lambda)
      atTop (nhds 0) := by
  have hinv : Tendsto (fun lambda : ℝ => 1 / lambda) atTop (nhds 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero :
      Tendsto (fun lambda : ℝ => lambda⁻¹) atTop (nhds 0))
  have hrpow : Tendsto (fun lambda : ℝ => lambda ^ (-(1 / 2 : ℝ)))
      atTop (nhds 0) := by
    simpa only using tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))
  have hconst : Tendsto (fun _ : ℝ => C) atTop (nhds C) :=
    tendsto_const_nhds
  unfold Chemotaxis.PDE.restartedKernelMassPositive
  simpa only [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    zero_add, zero_mul, add_zero, mul_zero] using
    (hconst.mul
      (hinv.add (hrpow.mul_const (Real.Gamma (1 / 2 : ℝ)))))
/-- A positive artificial damping rate can always be chosen so that the
common cap-kernel mass is strictly below one. -/
theorem exists_pos_capMildDampedKernelMass_lt_one
    (C : ℝ) :
    ∃ lambda : ℝ, 0 < lambda ∧
      Chemotaxis.PDE.restartedKernelMassPositive
        C (1 / 2 : ℝ) lambda < 1 := by
  have hlim := tendsto_capMildDampedKernelMass_atTop_zero C
  have hlt : ∀ᶠ lambda in atTop,
      Chemotaxis.PDE.restartedKernelMassPositive
        C (1 / 2 : ℝ) lambda < 1 :=
    (tendsto_order.1 hlim).2 _ zero_lt_one
  have hboth : ∀ᶠ lambda in atTop,
      Chemotaxis.PDE.restartedKernelMassPositive
          C (1 / 2 : ℝ) lambda < 1 ∧ 0 < lambda :=
    hlt.and (eventually_gt_atTop (0 : ℝ))
  rcases hboth.exists with ⟨lambda, hlambda, hpos⟩
  exact ⟨lambda, hpos, hlambda⟩
/-- At a fixed cap, the damped Picard family passes to the canonical BUC
fixed point with the same explicit exponentially growing radius. -/
theorem exists_capWeighted_coMoving_mildFixedPoint_differenceL2_le_damped
    (p : CMParams) {M T eta R c B₀ lambda : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (heta_one : eta < 1) (hB₀ : 0 ≤ B₀) (hlambda : 0 < lambda)
    (hq : Chemotaxis.PDE.restartedKernelMassPositive
      (capMildKernelCommonConstant p M eta c T)
      (1 / 2 : ℝ) lambda < 1)
    (u₀₂ u₀₁ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀₁) W)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hdata_meas : Measurable (fun y : ℝ => u₀₂.1 y - u₀₁.1 y))
    (hdata_cap : Integrable (fun y : ℝ => capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2)
    (z : Set.Icc (0 : ℝ) T) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1))) ∧
      ‖Z‖ ≤ capMildDampedBallRadius p M T eta c B₀ lambda *
        Real.exp (lambda * z.1) := by
  rcases
      exists_bound_capWeighted_coMoving_bucMildPicardFrom_differenceL2_le_damped
        p hM hT heta heta_one hB₀ hlambda hq u₀₂ u₀₁ W hfixed
          hdata_meas hdata_cap hdata_energy with
    ⟨B, hBdef, _hB₀B, hB, hpicard⟩
  let Bz : ℝ := B * Real.exp (lambda * z.1)
  have hBz : 0 ≤ Bz := by
    dsimp only [Bz]
    exact mul_nonneg hB (Real.exp_nonneg _)
  have hpicard_energy : ∀ n : ℕ,
      Integrable (fun x : ℝ =>
        (capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1))) ^ 2) ∧
      (∫ x : ℝ,
        (capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1))) ^ 2) ≤ Bz ^ 2 := by
    intro n
    obtain ⟨Zn, hZnrep, hZnnorm⟩ := hpicard n z
    have hraw := capEnergy_of_wholeLineRealL2_rep hBz Zn hZnrep hZnnorm
    constructor
    · refine hraw.1.congr (ae_of_all _ ?_)
      intro x
      exact (capWeightSqrt_mul_sq_eq eta R x
        ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
          (x + c * z.1) - (W z).1 (x + c * z.1))).symm
    · calc
        (∫ x : ℝ,
          (capWeightSqrt eta R x *
            ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
                (x + c * z.1) -
              (W z).1 (x + c * z.1))) ^ 2) =
            ∫ x : ℝ, capWeight eta R x *
              |(wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
                  (x + c * z.1) -
                (W z).1 (x + c * z.1)| ^ 2 := by
          apply integral_congr_ae
          exact ae_of_all _ (fun x =>
            capWeightSqrt_mul_sq_eq eta R x
              ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
                (x + c * z.1) - (W z).1 (x + c * z.1)))
        _ ≤ Bz ^ 2 := hraw.2
  have hlimit :=
    exists_capWeighted_mildFixedPoint_differenceL2_of_picard_uniform
      p hM hT heta hBz u₀₂ hsmall W z
      (fun n => by
        simpa only [wholeLineCauchyBUCMildPicardFrom] using
          (hpicard_energy n).1)
      (fun n => by
        simpa only [wholeLineCauchyBUCMildPicardFrom] using
          (hpicard_energy n).2)
  simpa only [Bz, hBdef] using hlimit
/-- Monotone cap exhaustion upgrades the finite-cap damped estimate to the
exact exponential weight, quantitatively and at every slice of the restart
window. -/
theorem coMoving_mildFixedPoint_difference_fullWeightedL2_integrable_and_integral_le_damped
    (p : CMParams) {M T eta c B₀ lambda : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 < eta)
    (heta_one : eta < 1) (hB₀ : 0 ≤ B₀) (hlambda : 0 < lambda)
    (hq : Chemotaxis.PDE.restartedKernelMassPositive
      (capMildKernelCommonConstant p M eta c T)
      (1 / 2 : ℝ) lambda < 1)
    (u₀₂ u₀₁ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀₁) W)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2)
    (z : Set.Icc (0 : ℝ) T) :
    Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1)| ^ 2) ∧
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1)| ^ 2) ≤
        (capMildDampedBallRadius p M T eta c B₀ lambda *
          Real.exp (lambda * z.1)) ^ 2 := by
  let D : ℝ := capMildDampedBallRadius p M T eta c B₀ lambda
  let Bz : ℝ := D * Real.exp (lambda * z.1)
  have hD : 0 ≤ D := by
    dsimp only [D, capMildDampedBallRadius]
    have hG : 0 ≤ capMildGrowthBound eta c T := by
      unfold capMildGrowthBound
      exact (Real.exp_pos _).le
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hG) hB₀)
      (sub_nonneg.mpr hq.le)
  have hBz : 0 ≤ Bz := by
    dsimp only [Bz]
    exact mul_nonneg hD (Real.exp_nonneg _)
  let w : ℝ → ℝ := fun x =>
    (wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
        (x + c * z.1) -
      (W z).1 (x + c * z.1)
  have hw : Continuous w := by
    dsimp only [w]
    exact ((wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1.continuous.comp
      (continuous_id.add continuous_const)).sub
        ((W z).1.continuous.comp (continuous_id.add continuous_const))
  have hdata_cont : Continuous (fun y : ℝ => u₀₂.1 y - u₀₁.1 y) :=
    u₀₂.1.continuous.sub u₀₁.1.continuous
  have hcap_rep : ∀ n : ℕ, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta (n : ℝ) x * w x) ∧ ‖Z‖ ≤ Bz := by
    intro n
    have hdata_cap : Integrable (fun y : ℝ =>
        capWeight eta (n : ℝ) y * |u₀₂.1 y - u₀₁.1 y| ^ 2) :=
      capWeight_mul_sq_integrable_of_full hdata_cont hdata_full
    have hdata_cap_energy :
        (∫ y : ℝ, capWeight eta (n : ℝ) y *
          |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2 := by
      calc
        (∫ y : ℝ, capWeight eta (n : ℝ) y *
            |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤
            ∫ y : ℝ, Real.exp (2 * eta * y) *
              |u₀₂.1 y - u₀₁.1 y| ^ 2 := by
          apply integral_mono hdata_cap hdata_full
          intro y
          exact mul_le_mul_of_nonneg_right
            (capWeight_le_full eta (n : ℝ) y) (sq_nonneg _)
        _ ≤ B₀ ^ 2 := hdata_energy
    simpa only [w, Bz, D] using
      exists_capWeighted_coMoving_mildFixedPoint_differenceL2_le_damped
        p hM hT heta.le heta_one hB₀ hlambda hq u₀₂ u₀₁ W hfixed
          hsmall hdata_cont.measurable hdata_cap hdata_cap_energy z
  have hcap_int : ∀ n : ℕ,
      Integrable (fun x : ℝ => capWeight eta (n : ℝ) x * |w x| ^ 2) := by
    intro n
    obtain ⟨Z, hZrep, hZnorm⟩ := hcap_rep n
    exact (capEnergy_of_wholeLineRealL2_rep hBz Z hZrep hZnorm).1
  have hcap_bound : ∀ n : ℕ,
      (∫ x : ℝ, capWeight eta (n : ℝ) x * |w x| ^ 2) ≤ Bz ^ 2 := by
    intro n
    obtain ⟨Z, hZrep, hZnorm⟩ := hcap_rep n
    exact (capEnergy_of_wholeLineRealL2_rep hBz Z hZrep hZnorm).2
  have hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2) :=
    fullWeightedL2_integrable_of_uniform_cap
      (C := Bz ^ 2) heta hw hcap_int hcap_bound
  change Integrable (fun x : ℝ => Real.exp (2 * eta * x) * |w x| ^ 2) ∧
    (∫ x : ℝ, Real.exp (2 * eta * x) * |w x| ^ 2) ≤ Bz ^ 2
  refine ⟨hfull, ?_⟩
  exact le_of_tendsto (tentEnergy_mono_limit heta hw hfull)
    (Eventually.of_forall hcap_bound)
/-- Fully discharged finite-horizon exact-weight H0 propagation.  The
artificial damping rate and the resulting uniform radius are constructed
internally, so no weighted closed-ball or cap-kernel smallness assumption is
left in the interface. -/
theorem exists_bound_coMoving_mildFixedPoint_difference_fullWeightedL2_finiteHorizon
    (p : CMParams) {M T eta c B₀ : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 < eta)
    (heta_one : eta < 1) (hB₀ : 0 ≤ B₀)
    (u₀₂ u₀₁ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀₁) W)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
          |(wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1)| ^ 2) ∧
        (∫ x : ℝ, Real.exp (2 * eta * x) *
          |(wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1)| ^ 2) ≤ B ^ 2 := by
  let C : ℝ := capMildKernelCommonConstant p M eta c T
  rcases exists_pos_capMildDampedKernelMass_lt_one C with
    ⟨lambda, hlambda, hqC⟩
  have hq : Chemotaxis.PDE.restartedKernelMassPositive
      (capMildKernelCommonConstant p M eta c T)
      (1 / 2 : ℝ) lambda < 1 := by
    simpa only [C] using hqC
  let D : ℝ := capMildDampedBallRadius p M T eta c B₀ lambda
  let B : ℝ := D * Real.exp (lambda * T)
  have hD : 0 ≤ D := by
    dsimp only [D, capMildDampedBallRadius]
    have hG : 0 ≤ capMildGrowthBound eta c T := by
      unfold capMildGrowthBound
      exact (Real.exp_pos _).le
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hG) hB₀)
      (sub_nonneg.mpr hq.le)
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg hD (Real.exp_nonneg _)
  refine ⟨B, hB, ?_⟩
  intro z
  have hzbound :=
    coMoving_mildFixedPoint_difference_fullWeightedL2_integrable_and_integral_le_damped
      p hM hT heta heta_one hB₀ hlambda hq u₀₂ u₀₁ W hfixed hsmall
        hdata_full hdata_energy z
  refine ⟨hzbound.1, hzbound.2.trans ?_⟩
  have hexp : Real.exp (lambda * z.1) ≤ Real.exp (lambda * T) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left z.2.2 hlambda.le
  have hDz : D * Real.exp (lambda * z.1) ≤ B := by
    dsimp only [B]
    exact mul_le_mul_of_nonneg_left hexp hD
  simpa only [D] using (sq_le_sq₀
    (mul_nonneg hD (Real.exp_nonneg _)) hB).2 hDz
end Chemotaxis.Paper1
end
end

section
open Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Full exponential H0 control dominates the value energy at every fixed
logistic cap, with the same bound. -/
theorem capWeighted_value_integrable_and_energy_le_of_fullWeightedL2
    {eta R F : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2))
    (hfull_energy : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2) :
    Integrable (fun x : ℝ => capWeight eta R x * |w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤ F ^ 2 := by
  have hcap : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2) :=
    capWeight_mul_sq_integrable_of_full hw hfull
  refine ⟨hcap, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤
        ∫ x : ℝ, Real.exp (2 * eta * x) * |w x| ^ 2 := by
      apply integral_mono hcap hfull
      intro x
      exact mul_le_mul_of_nonneg_right
        (capWeight_le_full eta R x) (sq_nonneg _)
    _ ≤ F ^ 2 := hfull_energy
/-- Full exponential H0 control produces the crude fixed-step raw-DQ cap
bound.  The displayed constant depends on the step but not on the cap
radius. -/
theorem capWeighted_rawSpatialDifferenceQuotient_integrable_and_energy_le_of_fullWeightedL2
    {eta R h F : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0) (hF : 0 ≤ F)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2))
    (hfull_energy : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2) :
    Integrable (fun x : ℝ => capWeight eta R x *
      |rawSpatialDifferenceQuotient eta h w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h w x| ^ 2) ≤
      (eta * F +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F) ^ 2 := by
  have hvalue :=
    capWeighted_value_integrable_and_energy_le_of_fullWeightedL2
      (R := R) hw hfull hfull_energy
  obtain ⟨Z, hZrep, hZnorm⟩ :=
    exists_capWeighted_rawSpatialDifferenceQuotientL2_of_value
      heta hh hF hw hvalue.1 hvalue.2
  have hK : 0 ≤ eta * F +
      Real.sqrt
        (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F :=
    add_nonneg (mul_nonneg heta hF)
      (mul_nonneg (Real.sqrt_nonneg _) hF)
  have hcap := capEnergy_of_wholeLineRealL2_rep hK Z
    (by simpa only [rawSpatialDifferenceQuotient] using hZrep) hZnorm
  exact hcap
/-- Bundled fixed-cap value/raw-DQ inputs obtained from one exact-weight H0
bound. -/
theorem capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
    {eta R h F : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0) (hF : 0 ≤ F)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2))
    (hfull_energy : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2) :
    (Integrable (fun x : ℝ => capWeight eta R x * |w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤ F ^ 2) ∧
    (Integrable (fun x : ℝ => capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h w x| ^ 2) ≤
      (eta * F +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F) ^ 2) := by
  exact ⟨
    capWeighted_value_integrable_and_energy_le_of_fullWeightedL2
      (R := R) hw hfull hfull_energy,
    capWeighted_rawSpatialDifferenceQuotient_integrable_and_energy_le_of_fullWeightedL2
      (R := R) heta hh hF hw hfull hfull_energy⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The exact-weight initial distance to a traveling wave supplies all four
fixed-cap inputs consumed by the concrete raw-DQ PDE step.  The raw-DQ radius
is exposed explicitly so that its `|h⁻¹|` loss can be used by the subsequent
Henry-profile closure. -/
theorem exists_uniform_capWeighted_mildFixedPoint_wave_value_rawDQ_hypotheses_finiteHorizon
    (p : CMParams)
    {M T eta c h B₀ D E Kflux FD B : ℝ}
    (hT : 0 ≤ T) (heta : 0 < eta) (heta_one : eta < 1)
    (hh : h ≠ 0) (hB₀ : 0 ≤ B₀)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ t, 0 < t → ∀ x, IntervalIntegrable
      (fun q : ℝ => movingFrameHeatGradOp c q
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 t)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀.1 y - Uw y| ^ 2))
    (hdata_energy : (∫ y : ℝ, Real.exp (2 * eta * y) *
      |u₀.1 y - Uw y| ^ 2) ≤ B₀ ^ 2) :
    ∃ F X : ℝ, 0 ≤ F ∧ 0 ≤ X ∧
      X = eta * F +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F ∧
      ∀ R : ℝ,
        (∀ s ∈ Set.Icc (0 : ℝ) T, Integrable (fun x : ℝ =>
          capWeight eta R x *
            |(wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildFixedPoint p
                  (zero_le_one.trans
                    ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                  hT u₀ hsmall) s).1 (x + c * s) - Uw x| ^ 2)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) T, Integrable (fun x : ℝ =>
          capWeight eta R x *
            |eta * ((wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildFixedPoint p
                  (zero_le_one.trans
                    ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                  hT u₀ hsmall) s).1 (x + c * s) - Uw x) +
              spatialDifferenceQuotient h (fun y =>
                (wholeLineBUCTrajectoryExtend hT
                  (wholeLineCauchyBUCMildFixedPoint p
                    (zero_le_one.trans
                      ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                    hT u₀ hsmall) s).1 (y + c * s) - Uw y) x| ^ 2)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) T,
          (∫ x : ℝ, capWeight eta R x *
            |eta * ((wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildFixedPoint p
                  (zero_le_one.trans
                    ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                  hT u₀ hsmall) s).1 (x + c * s) - Uw x) +
              spatialDifferenceQuotient h (fun y =>
                (wholeLineBUCTrajectoryExtend hT
                  (wholeLineCauchyBUCMildFixedPoint p
                    (zero_le_one.trans
                      ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                    hT u₀ hsmall) s).1 (y + c * s) - Uw y) x| ^ 2) ≤
            X ^ 2) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) T,
          (∫ x : ℝ, capWeight eta R x *
            |(wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildFixedPoint p
                  (zero_le_one.trans
                    ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                  hT u₀ hsmall) s).1 (x + c * s) - Uw x| ^ 2) ≤
            F ^ 2) := by
  have hM1 : 1 ≤ M :=
    (MChi_ge_one_of_travelingWave hTW hbound).trans hMChi
  have hM : 0 ≤ M := zero_le_one.trans hM1
  let hUunif : UniformContinuous Uw :=
    travelingWave_U_uniformContinuous hTW hreg.U_cont
  let hUM : ∀ x, |Uw x| ≤ M := fun x => by
    rw [abs_of_pos (hTW.U_pos x)]
    exact (hbound.le_MChi x).trans hMChi
  let uW : WholeLineBUC :=
    wholeLineTranslatedProfileBUC Uw hUunif M hUM c 0
  let W : WholeLineBUCTrajectory T :=
    wholeLineTranslatedProfileTrajectoryFrom hT Uw hUunif M hUM c 0
  have hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT uW) W := by
    simpa only [hUunif, hUM, uW, W] using
      (IsTravelingWave.translatedProfileTrajectoryFrom_isFixedPt
        p hTW hbound hreg hT hMChi
        hD hFD hB hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont
        hreact hreact_cont hgrad_int (a := 0))
  have hdata_full' : Integrable (fun y : ℝ =>
      Real.exp (2 * eta * y) * |u₀.1 y - uW.1 y| ^ 2) := by
    simpa only [uW, wholeLineTranslatedProfileBUC_apply, mul_zero, sub_zero]
      using hdata_full
  have hdata_energy' : (∫ y : ℝ,
      Real.exp (2 * eta * y) * |u₀.1 y - uW.1 y| ^ 2) ≤ B₀ ^ 2 := by
    simpa only [uW, wholeLineTranslatedProfileBUC_apply, mul_zero, sub_zero]
      using hdata_energy
  obtain ⟨F, hF, hH₀⟩ :=
    exists_bound_coMoving_mildFixedPoint_difference_fullWeightedL2_finiteHorizon
      p hM hT heta heta_one hB₀ u₀ uW W hfixed hsmall
        hdata_full' hdata_energy'
  let X : ℝ := eta * F +
    Real.sqrt
      (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F
  have hX : 0 ≤ X := by
    dsimp only [X]
    exact add_nonneg (mul_nonneg heta.le hF)
      (mul_nonneg (Real.sqrt_nonneg _) hF)
  refine ⟨F, X, hF, hX, rfl, ?_⟩
  intro R
  let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  have hinputs : ∀ s ∈ Set.Icc (0 : ℝ) T,
      let w : ℝ → ℝ := fun x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - Uw x
      (Integrable (fun x : ℝ => capWeight eta R x * |w x| ^ 2) ∧
        (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤ F ^ 2) ∧
      (Integrable (fun x : ℝ => capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h w x| ^ 2) ∧
        (∫ x : ℝ, capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h w x| ^ 2) ≤ X ^ 2) := by
    intro s hs
    let z : Set.Icc (0 : ℝ) T := ⟨s, hs⟩
    let w : ℝ → ℝ := fun x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - Uw x
    have hext : wholeLineBUCTrajectoryExtend hT Traj s = Traj z :=
      wholeLineBUCTrajectoryExtend_eq hT Traj hs
    have hWshift : ∀ x : ℝ, (W z).1 (x + c * s) = Uw x := by
      intro x
      dsimp only [W, wholeLineTranslatedProfileTrajectoryFrom_apply]
      congr 1
      ring
    have hw : Continuous w := by
      exact ((wholeLineBUCTrajectoryExtend hT Traj s).1.continuous.comp
        (continuous_id.add continuous_const)).sub hreg.U_cont
    have hfun : (fun x : ℝ =>
        Real.exp (2 * eta * x) * |w x| ^ 2) =
        fun x : ℝ => Real.exp (2 * eta * x) *
          |(Traj z).1 (x + c * z.1) - (W z).1 (x + c * z.1)| ^ 2 := by
      funext x
      dsimp only [w, z]
      rw [hext, hWshift]
    have hfull : Integrable (fun x : ℝ =>
        Real.exp (2 * eta * x) * |w x| ^ 2) := by
      rw [hfun]
      exact (hH₀ z).1
    have hfull_energy : (∫ x : ℝ,
        Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2 := by
      rw [hfun]
      exact (hH₀ z).2
    have hcap := capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
      (R := R) heta.le hh hF hw hfull hfull_energy
    refine ⟨hcap.1, hcap.2.1, ?_⟩
    dsimp only [X]
    exact hcap.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    exact (hinputs s hs).1.1
  · intro s hs
    simpa only [rawSpatialDifferenceQuotient] using (hinputs s hs).2.1
  · intro s hs
    simpa only [rawSpatialDifferenceQuotient] using (hinputs s hs).2.2
  · intro s hs
    exact (hinputs s hs).1.2
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Exponential conjugation of the undamped moving heat flow.  Unlike the
modified-semigroup identity, no residual `exp (-t)` factor remains. -/
theorem exp_mul_wholeLineDriftHeatOp_eq_weightedMovingHeatEta
    {eta c t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    Real.exp (eta * x) * wholeLineDriftHeatOp c t f x =
      weightedMovingHeatEta eta c t
        (fun y => Real.exp (eta * y) * f y) x := by
  have hbase := exp_mul_movingFrameHeatOp_eq_weightedMovingHeatEta
    ht f x (eta := eta) (c := c)
  unfold wholeLineDriftHeatOp wholeLineCauchyMovingHeatOp
  unfold movingFrameHeatOp at hbase
  rw [show Real.exp (eta * x) *
      (Real.exp t * wholeLineCauchyHeatOp t f (x + c * t)) =
      Real.exp t *
        (Real.exp (eta * x) *
          wholeLineCauchyHeatOp t f (x + c * t)) by ring,
    hbase]
  rw [← mul_assoc, ← Real.exp_add]
  simp
/-- Exponential conjugation of the canonical co-moving drift restart gives
the exact-weight full-generator restart.  The source is the physical
chemotaxis/reaction forcing itself; no damping term and no differentiated
weighted flux are introduced. -/
theorem wholeLineCauchyBUCMildFixedPoint_weighted_generator_restart
    (p : CMParams) {M T a b theta zeta eta c D E : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hrel : zeta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw))) (x : ℝ) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s y =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 y
    let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
    weightedPopulation eta (coMovingPath c u) Uw b x =
      weightedMovingHeatEta eta c (b - a)
          (weightedPopulation eta (coMovingPath c u) Uw a) x +
        ∫ s in a..b, weightedMovingHeatEta eta c (b - s)
          (weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) Uw Vw s) x := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let Ext : ℝ → WholeLineBUC := wholeLineBUCTrajectoryExtend hT Traj
  let u : ℝ → ℝ → ℝ := fun s y => (Ext s).1 y
  let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
  have hraw :=
    wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_drift_restart
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1 hzeta0 hzeta1 hrel
        hstrip hTW hbound hreg hD hE hUd hUdd hUddcont x
  have hhom := exp_mul_wholeLineDriftHeatOp_eq_weightedMovingHeatEta
    (eta := eta) (c := c) (t := b - a) (sub_pos.mpr hab)
      (fun y => (Ext a).1 (y + c * a) - Uw y) x
  change Real.exp (eta * x) * ((Ext b).1 (x + c * b) - Uw x) = _
  rw [show (Ext b).1 (x + c * b) - Uw x =
      wholeLineDriftHeatOp c (b - a)
          (fun y => (Ext a).1 (y + c * a) - Uw y) x +
        ∫ s in a..b, wholeLineDriftHeatOp c (b - s)
          (canonicalGeneratorForcingRaw p c hM hT
            Traj Uw Vw s) x by
      simpa [Traj, Ext] using hraw,
    mul_add, hhom]
  change weightedMovingHeatEta eta c (b - a)
      (weightedPopulation eta (coMovingPath c u) Uw a) x +
      Real.exp (eta * x) *
        ∫ s in a..b, wholeLineDriftHeatOp c (b - s)
          (canonicalGeneratorForcingRaw p c hM hT
            Traj Uw Vw s) x = _
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume b] with s hsb hsI
  rw [Set.uIoc_of_le hab.le] at hsI
  have hsb' : s < b := lt_of_le_of_ne hsI.2 hsb
  have hs0 : 0 ≤ s := ha.le.trans hsI.1.le
  have hsT : s ≤ T := hsI.2.trans hbT.le
  let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0, hsT⟩
  have hstripS : ∀ y, (Ext s).1 y ∈ Set.Icc (0 : ℝ) M := by
    intro y
    rw [show Ext s = Traj zs by
      exact wholeLineBUCTrajectoryExtend_eq hT Traj zs.2]
    exact hstrip zs y
  have hconj := exp_mul_wholeLineDriftHeatOp_eq_weightedMovingHeatEta
    (eta := eta) (c := c) (t := b - s) (sub_pos.mpr hsb')
      (canonicalGeneratorForcingRaw p c hM hT Traj Uw Vw s) x
  rw [hconj]
  congr 2
  funext y
  simpa [u, v, Ext, Traj] using
    (canonicalGeneratorForcingRaw_exp_eq_weighted
      (eta := eta) (c := c) (s := s)
      p hM hT Traj Uw Vw hstripS y)
/-- A pointwise full-generator restart lifts directly to `L²` under
joint measurability, a uniform forcing square budget, and measurable `L²`
realizations.  Neither the state nor the forcing trajectory is assumed
continuous in time. -/
theorem weightedMovingHeatFullGeneratorCandidate_eq_of_pointwise_restart_bounded_measurable
    {eta c a r Cf : ℝ} (har : a < r) (hCf : 0 ≤ Cf)
    {z f : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hz_joint : Measurable (Function.uncurry z))
    (hf_joint : Measurable (Function.uncurry f))
    (hz_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => z q x ^ 2) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ Cf)
    (hFrep : ∀ q ∈ Set.Icc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hFtime : AEStronglyMeasurable F volume)
    (hpoint : ∀ᵐ x ∂volume,
      z r x = weightedMovingHeatEta eta c (r - a) (z a) x +
        ∫ q in a..r,
          weightedMovingHeatEta eta c (r - q) (f q) x) :
    wholeLineRealL2Total (z r) =
      weightedMovingHeatFullGeneratorCandidate eta c a
        (wholeLineRealL2Total (z a)) F r := by
  have hz_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (z q) volume := by
    intro q hq
    exact hz_joint.of_uncurry_left.aestronglyMeasurable
  have hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume := by
    intro q hq
    exact hf_joint.of_uncurry_left.aestronglyMeasurable
  have hFeq : ∀ q ∈ Set.Icc a r,
      wholeLineRealL2Total (f q) = F q := by
    intro q hq
    apply Lp.ext
    filter_upwards [wholeLineRealL2Total_coe_ae (f q)
        (hf_meas q hq) (hf_sq q hq), hFrep q hq]
      with x htotal hrep
    rw [htotal, hrep]
  have hhistF : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      (volume.restrict (Set.Icc a r)) :=
    weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_aestronglyMeasurable
      (eta := eta) (c := c) (tau := r) (a := a) (r := r) hFtime
  have hhistTotal : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q)))
      (volume.restrict (Set.Icc a r)) := by
    apply hhistF.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    rw [hFeq q hq]
  have hjointHeat : AEStronglyMeasurable
      (fun w : ℝ × ℝ =>
        weightedMovingHeatEta eta c (r - w.1) (f w.1) w.2)
      ((volume.restrict (Set.Ioc a r)).prod volume) :=
    (weightedMovingHeatEta_history_stronglyMeasurable_of_joint_measurable_bounded
      (eta := eta) (c := c) (tau := r) hf_joint).aestronglyMeasurable
  have hraw :=
    weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise_total_of_uniform_square_bound
      (eta := eta) (c := c) har hCf hz_meas hz_sq hf_meas hf_sq
        hf_le hhistTotal hjointHeat hpoint
  rw [hraw]
  unfold weightedMovingHeatFullGeneratorCandidate
  congr 1
  apply intervalIntegral.integral_congr
  intro q hq
  rw [Set.uIcc_of_le har.le] at hq
  change weightedMovingHeatL2Semigroup eta c (r - q)
      (wholeLineRealL2Total (f q)) =
    weightedMovingHeatL2Semigroup eta c (r - q) (F q)
  rw [hFeq q hq]
/-- Closed-window form of the continuity-free pointwise-to-`L²` lift.  The
left endpoint is the semigroup identity; every later terminal slice uses the
same joint measurability, square budget, and measurable Hilbert forcing. -/
theorem
    weightedMovingHeatFullGeneratorCandidate_eq_on_window_of_pointwise_restart_bounded_measurable
    {eta c a r Cf : ℝ} (hCf : 0 ≤ Cf)
    {z f : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hz_joint : Measurable (Function.uncurry z))
    (hf_joint : Measurable (Function.uncurry f))
    (hz_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => z q x ^ 2) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ Cf)
    (hFrep : ∀ q ∈ Set.Icc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hFtime : AEStronglyMeasurable F volume)
    (hpoint : ∀ t ∈ Set.Ioc a r, ∀ᵐ x ∂volume,
      z t x = weightedMovingHeatEta eta c (t - a) (z a) x +
        ∫ q in a..t,
          weightedMovingHeatEta eta c (t - q) (f q) x) :
    ∀ t ∈ Set.Icc a r,
      wholeLineRealL2Total (z t) =
        weightedMovingHeatFullGeneratorCandidate eta c a
          (wholeLineRealL2Total (z a)) F t := by
  intro t ht
  rcases ht.1.eq_or_lt with hta | hat
  · subst t
    simp [weightedMovingHeatFullGeneratorCandidate,
      weightedMovingHeatL2Semigroup_zero]
  · exact
      weightedMovingHeatFullGeneratorCandidate_eq_of_pointwise_restart_bounded_measurable
        hat hCf hz_joint hf_joint
          (fun q hq => hz_sq q ⟨hq.1, hq.2.trans ht.2⟩)
          (fun q hq => hf_sq q ⟨hq.1, hq.2.trans ht.2⟩)
          (fun q hq => hf_le q ⟨hq.1, hq.2.trans ht.2⟩)
          (fun q hq => hFrep q ⟨hq.1, hq.2.trans ht.2⟩)
          hFtime (hpoint t ⟨hat, ht.2⟩)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The traveling-wave `H0` producer can be normalized so that its exact
exponential-weight radius is chosen before any spatial-difference step. -/
theorem exists_uniform_fullWeighted_mildFixedPoint_wave_value_hypotheses_finiteHorizon
    (p : CMParams)
    {M T eta c B₀ D E Kflux FD B : ℝ}
    (hT : 0 ≤ T) (heta : 0 < eta) (heta_one : eta < 1)
    (hB₀ : 0 ≤ B₀)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ t, 0 < t → ∀ x, IntervalIntegrable
      (fun q : ℝ => movingFrameHeatGradOp c q
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 t)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀.1 y - Uw y| ^ 2))
    (hdata_energy : (∫ y : ℝ, Real.exp (2 * eta * y) *
      |u₀.1 y - Uw y| ^ 2) ≤ B₀ ^ 2) :
    ∃ F : ℝ, 0 ≤ F ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
          |(wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p
                (zero_le_one.trans
                  ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                hT u₀ hsmall) s).1 (x + c * s) - Uw x| ^ 2) ∧
        (∫ x : ℝ, Real.exp (2 * eta * x) *
          |(wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p
                (zero_le_one.trans
                  ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                hT u₀ hsmall) s).1 (x + c * s) - Uw x| ^ 2) ≤ F ^ 2 := by
  have hM : 0 ≤ M :=
    zero_le_one.trans ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi)
  obtain ⟨F, X, hF, _hX, _hXeq, hcap⟩ :=
    exists_uniform_capWeighted_mildFixedPoint_wave_value_rawDQ_hypotheses_finiteHorizon
      p hT heta heta_one (by norm_num : (1 : ℝ) ≠ 0) hB₀ u₀ hsmall
        hTW hbound hreg hMChi hD hFD hB hUd hUdd hUddcont hflux
        hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int
        hdata_full hdata_energy
  refine ⟨F, hF, ?_⟩
  intro s hs
  let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let w : ℝ → ℝ := fun x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - Uw x
  have hw : Continuous w := by
    exact ((wholeLineBUCTrajectoryExtend hT Traj s).1.continuous.comp
      (continuous_id.add continuous_const)).sub hreg.U_cont
  have hcap_int : ∀ n : ℕ,
      Integrable (fun x : ℝ => capWeight eta (n : ℝ) x * |w x| ^ 2) := by
    intro n
    simpa only [w, Traj] using (hcap (n : ℝ)).1 s hs
  have hcap_bound : ∀ n : ℕ,
      (∫ x : ℝ, capWeight eta (n : ℝ) x * |w x| ^ 2) ≤ F ^ 2 := by
    intro n
    simpa only [w, Traj] using (hcap (n : ℝ)).2.2.2 s hs
  have hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2) :=
    fullWeightedL2_integrable_of_uniform_cap
      (C := F ^ 2) heta hw hcap_int hcap_bound
  refine ⟨?_, ?_⟩
  · simpa only [w, Traj] using hfull
  · have hlimit := tentEnergy_mono_limit heta hw hfull
    have hle := le_of_tendsto hlimit (Eventually.of_forall hcap_bound)
    simpa only [w, Traj] using hle
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The signal component of a regular traveling wave is `C²`; continuity
of its second derivative follows directly from the elliptic wave ODE. -/
theorem TravelingWaveRegularity.V_contDiff_two
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V)
    (hTW : IsTravelingWave p c U V) :
    ContDiff ℝ 2 V := by
  have hVdiff : Differentiable ℝ V := hreg.V_diff
  have hVderivDiff : Differentiable ℝ (deriv V) := hreg.V_deriv_diff
  have hsecondEq : deriv (deriv V) = fun x => V x - (U x) ^ p.γ := by
    funext x
    have hiD2 : iteratedDeriv 2 V x = deriv (deriv V) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    have hode := hTW.ode_V x
    rw [hiD2] at hode
    linarith
  have hsecondCont : Continuous (deriv (deriv V)) := by
    rw [hsecondEq]
    exact hVdiff.continuous.sub
      (hreg.U_cont.rpow_const
        (fun _ => Or.inr (by linarith [p.hγ] : 0 ≤ p.γ)))
  have hderivC1 : ContDiff ℝ 1 (deriv V) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hVderivDiff, hsecondCont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hVdiff, by simp, hderivC1⟩
/-- The population component of a regular traveling wave is `C²`; the
wave equation realizes its second derivative as a continuous lower-order
expression. -/
theorem TravelingWaveRegularity.U_contDiff_two
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V)
    (hTW : IsTravelingWave p c U V) :
    ContDiff ℝ 2 U := by
  have hUdiff : Differentiable ℝ U := hreg.U_diff
  have hVdiff : Differentiable ℝ V := hreg.V_diff
  have hVderivDiff : Differentiable ℝ (deriv V) := hreg.V_deriv_diff
  have hVxcont : Continuous (deriv V) := hVderivDiff.continuous
  have hU0 : ∀ x, 0 ≤ U x := fun x => (hTW.U_pos x).le
  have hsecondEq : deriv (deriv U) = fun x =>
      -(c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) * deriv U x +
        (p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
          U x * (1 - (U x) ^ p.α)) := by
    funext x
    have hchem := wave_chemotaxis_deriv_expand p (hreg.U_diff x)
      (hreg.V_deriv_diff x) (hU0 x)
      (by have := hTW.ode_V x; linarith)
    have hiD2 : iteratedDeriv 2 U x = deriv (deriv U) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    have hode := hTW.ode_U x
    rw [hchem, hiD2] at hode
    linarith
  have hpowm1 : Continuous (fun x => (U x) ^ (p.m - 1)) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hm] : 0 ≤ p.m - 1))
  have hpowm : Continuous (fun x => (U x) ^ p.m) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hm] : 0 ≤ p.m))
  have hpowgamma : Continuous (fun x => (U x) ^ p.γ) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hγ] : 0 ≤ p.γ))
  have hpowalpha : Continuous (fun x => (U x) ^ p.α) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hα] : 0 ≤ p.α))
  have hsecondCont : Continuous (deriv (deriv U)) := by
    rw [hsecondEq]
    have hchemCoeff : Continuous (fun x =>
        p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) :=
      (((continuous_const.mul continuous_const).mul hpowm1).mul hVxcont)
    have hdrift : Continuous (fun x =>
        c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) :=
      continuous_const.sub hchemCoeff
    have hfirst : Continuous (fun x =>
        -(c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) *
          deriv U x) :=
      hdrift.neg.mul hreg.deriv_U_cont
    have hsignal : Continuous (fun x => V x - (U x) ^ p.γ) :=
      hVdiff.continuous.sub hpowgamma
    have hchem : Continuous (fun x =>
        p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)) :=
      (continuous_const.mul hpowm).mul hsignal
    have honeMinus : Continuous (fun x => 1 - (U x) ^ p.α) :=
      continuous_const.sub hpowalpha
    have hreaction : Continuous (fun x => U x * (1 - (U x) ^ p.α)) :=
      hreg.U_cont.mul honeMinus
    exact hfirst.add (hchem.sub hreaction)
  have hderivC1 : ContDiff ℝ 1 (deriv U) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hreg.deriv_U_diff, hsecondCont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hUdiff, by simp, hderivC1⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A scalar family which is measurable in space and locally Holder in time,
uniformly in space, remains jointly measurable after clamping time to a
closed interval. -/
theorem measurable_uncurry_projIcc_of_local_rpow_holder
    {a b alpha H : ℝ} (hab : a ≤ b) (halpha : 0 < alpha) (hH : 0 ≤ H)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : ∀ q ∈ Set.Icc a b, Measurable (f q))
    (hf_holder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ∀ x : ℝ, |s - t| ≤ 1 →
        |f s x - f t x| ≤ H * |s - t| ^ alpha) :
    Measurable (Function.uncurry (fun q =>
      f ((Set.projIcc a b hab q : Set.Icc a b).1))) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro x
    apply continuous_of_local_rpow_holder halpha
    · intro s t hst
      let ps : ℝ := (Set.projIcc a b hab s : Set.Icc a b).1
      let pt : ℝ := (Set.projIcc a b hab t : Set.Icc a b).1
      have hps : ps ∈ Set.Icc a b := (Set.projIcc a b hab s).2
      have hpt : pt ∈ Set.Icc a b := (Set.projIcc a b hab t).2
      have hproj : |ps - pt| ≤ |s - t| := by
        have hraw := (LipschitzWith.projIcc hab).dist_le_mul s t
        have hsimpa := hraw; simp only [NNReal.coe_one, one_mul, Real.dist_eq, ps, pt] at hsimpa ⊢;
        exact hsimpa
      have hpow : |ps - pt| ^ alpha ≤ |s - t| ^ alpha :=
        Real.rpow_le_rpow (abs_nonneg _) hproj halpha.le
      rw [Real.norm_eq_abs]
      calc
        |f ps x - f pt x| ≤ H * |ps - pt| ^ alpha :=
          hf_holder ps hps pt hpt x (hproj.trans hst)
        _ ≤ H * |s - t| ^ alpha := mul_le_mul_of_nonneg_left hpow hH
  · intro q
    exact hf_meas _ (Set.projIcc a b hab q).2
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
/-- The canonical mild fixed point supplies the population strip and the
`C²` population/signal slices uniformly on every closed positive window. -/
theorem wholeLineCauchyBUCMildFixedPoint_positive_window_slice_data
    (p : CMParams) {M T a b c : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
    IsClassicalSolution p T u v ∧
      (∀ s ∈ Set.Icc a b, ∀ x,
        coMovingPath c u s x ∈ Set.Icc (0 : ℝ) M) ∧
      (∀ s ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c u s)) ∧
      ∀ s ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c v s) := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
  have hTpos : 0 < T := ha.trans_le (hab.trans hbT.le)
  have hsol : IsClassicalSolution p T u v := by
    simpa only [u, v, Traj] using
      (wholeLineCauchyBUCMildFixedPoint_isClassicalSolution
        p (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ))
          hM hTpos u₀ hsmall
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hstrip)
  have huM : ∀ s ∈ Set.Icc a b, ∀ x,
      coMovingPath c u s x ∈ Set.Icc (0 : ℝ) M := by
    intro s hs x
    let zs : Set.Icc (0 : ℝ) T :=
      ⟨s, ha.le.trans hs.1, hs.2.trans hbT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT Traj s = Traj zs :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zs.2
    simpa only [coMovingPath, u, hext] using hstrip zs (x + c * s)
  have hu2 : ∀ s ∈ Set.Icc a b,
      ContDiff ℝ 2 (coMovingPath c u s) := by
    intro s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    have hsT : s ≤ T := hs.2.trans hbT.le
    let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0.le, hsT⟩
    have hwindow : ∀ r ∈ Set.Icc (s / 2) s, ∀ x,
        (wholeLineBUCTrajectoryExtend hT Traj r).1 x ∈
          Set.Icc (0 : ℝ) M := by
      intro r hr x
      have hrT : r ∈ Set.Icc (0 : ℝ) T :=
        ⟨(half_pos hs0).le.trans hr.1, hr.2.trans hsT⟩
      rw [wholeLineBUCTrajectoryExtend_eq hT Traj hrT]
      exact hstrip ⟨r, hrT⟩ x
    have hslice : ContDiff ℝ 2 (fun x => (Traj zs).1 x) := by
      simpa only [Traj] using
        (wholeLineCauchyBUCMildFixedPoint_slice_contDiff_two_positive
          (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ))
          p hM hT u₀ hsmall zs hs0
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hwindow)
    have hext : wholeLineBUCTrajectoryExtend hT Traj s = Traj zs :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zs.2
    change ContDiff ℝ 2
      (fun x => (wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s))
    rw [hext]
    exact ContDiff.two_shift hslice (c * s)
  have hv2 : ∀ s ∈ Set.Icc a b,
      ContDiff ℝ 2 (coMovingPath c v s) := by
    intro s hs
    have huCphys : IsCUnifBdd (u s) := by
      dsimp only [u]
      exact WholeLineBUC.isCUnifBdd
        (wholeLineBUCTrajectoryExtend hT Traj s)
    have hu0phys : ∀ x, 0 ≤ u s x := by
      intro x
      have hsT : s ∈ Set.Icc (0 : ℝ) T :=
        ⟨ha.le.trans hs.1, hs.2.trans hbT.le⟩
      have hext := wholeLineBUCTrajectoryExtend_eq hT Traj hsT
      simpa only [u, hext] using (hstrip ⟨s, hsT⟩ x).1
    have hvEq : coMovingPath c v s =
        frozenElliptic p (coMovingPath c u s) := by
      change (fun x => frozenElliptic p (u s) (x + c * s)) =
        frozenElliptic p (fun x => u s (x + c * s))
      exact (frozenElliptic_comp_add_const_fun p huCphys hu0phys (c * s)).symm
    rw [hvEq]
    have huC : IsCUnifBdd (coMovingPath c u s) := by
      exact isCUnifBdd_comp_add_const huCphys (c * s)
    exact frozenElliptic_contDiff_two_of_cunifBdd_nonneg
      p huC (fun x => (huM s hs x).1)
  exact ⟨hsol, huM, hu2, hv2⟩
/-- Natural raw/weighted forcing data on a closed positive canonical
window.  The theorem exports one time exponent, one raw ceiling, spatial
continuity of every slice, and joint measurability of both clamped scalar
representatives. -/
theorem exists_canonicalGeneratorForcingRaw_positive_window_natural_data
    (p : CMParams) {M T a b eta c FD : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hMChi : MChi p ≤ M)
    (hFD : 0 ≤ FD)
    (hwaveFlux : ∀ x,
      |deriv (fun y => U y ^ p.m * deriv V y) x| ≤ FD) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
    ∃ alpha H D : ℝ,
      0 < alpha ∧ alpha ≤ 1 ∧ 0 ≤ H ∧ 0 ≤ D ∧
      (∀ s ∈ Set.Icc a b,
        Continuous (canonicalGeneratorForcingRaw
          p c hM hT Traj U V s)) ∧
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        |s - t| ≤ 1 →
        |canonicalGeneratorForcingRaw p c hM hT Traj U V s x -
            canonicalGeneratorForcingRaw p c hM hT Traj U V t x| ≤
          H * |s - t| ^ alpha) ∧
      (∀ s ∈ Set.Icc a b, ∀ x,
        |canonicalGeneratorForcingRaw
          p c hM hT Traj U V s x| ≤ D) ∧
      Measurable (Function.uncurry
        (canonicalGeneratorForcingRawPositiveWindowClamped
          p c hM hT Traj U V hab)) ∧
      Measurable (Function.uncurry
        (weightedGeneratorForcingPositiveWindowClamped
          p eta c hM hT Traj U V hab)) ∧
      ∀ s ∈ Set.Icc a b, ∀ x,
        weightedGeneratorForcingPositiveWindowClamped
            p eta c hM hT Traj U V hab s x =
          weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V s x := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
  obtain ⟨hsol, huM, hu2, hv2⟩ :=
    wholeLineCauchyBUCMildFixedPoint_positive_window_slice_data
      (c := c) p hM hT ha hab hbT u₀ hsmall hstrip
  have hU2 : ContDiff ℝ 2 U := hreg.U_contDiff_two hTW
  have hV2 : ContDiff ℝ 2 V := hreg.V_contDiff_two hTW
  have hUwM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M := by
    intro x
    exact ⟨(hbound.pos x).le, (hbound.le_MChi x).trans hMChi⟩
  have hstripWindow : ∀ s ∈ Set.Icc a b, ∀ x,
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x ∈
        Set.Icc (0 : ℝ) M := by
    intro s hs x
    have hsT : s ∈ Set.Icc (0 : ℝ) T :=
      ⟨ha.le.trans hs.1, hs.2.trans hbT.le⟩
    rw [wholeLineBUCTrajectoryExtend_eq hT Traj hsT]
    exact hstrip ⟨s, hsT⟩ x
  obtain ⟨alpha, H, halpha, halpha1, hH, hholderRaw⟩ :=
    exists_canonicalGeneratorForcingRaw_time_holder_positive_window
      p c hM hT ha hab hbT.le u₀ hsmall
        (theta := (1 / 2 : ℝ)) (zeta := (1 / 4 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hstrip U V
  obtain ⟨D, hD, hrawBound⟩ :=
    exists_canonicalGeneratorForcingRaw_uniform_bound_positive_window
      p c hM hT ha hab hbT.le u₀ hsmall
        (theta := (1 / 2 : ℝ)) (zeta := (1 / 4 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hstrip U V hUwM hFD hwaveFlux
  have hrawCont : ∀ s ∈ Set.Icc a b,
      Continuous (canonicalGeneratorForcingRaw
        p c hM hT Traj U V s) := by
    intro s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    have hsT : s < T := hs.2.trans_lt hbT
    have hF0 := weightedGeneratorForcing_continuous_of_classical_slices
      p (eta := (0 : ℝ)) hsol hs0 hsT hTW (hu2 s hs) (hv2 s hs) hU2 hV2
    apply hF0.congr
    intro x
    have hfactor := canonicalGeneratorForcingRaw_exp_eq_weighted
      (eta := (0 : ℝ)) (c := c) p hM hT Traj U V
        (hstripWindow s hs) x
    simpa only [zero_mul, Real.exp_zero, one_mul, u, v, Traj] using hfactor.symm
  have hholder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      |s - t| ≤ 1 →
      |canonicalGeneratorForcingRaw p c hM hT Traj U V s x -
          canonicalGeneratorForcingRaw p c hM hT Traj U V t x| ≤
        H * |s - t| ^ alpha := by
    intro s hs t ht x hst
    have hraw := hholderRaw s hs t ht x (by simpa [abs_sub_comm] using hst)
    simpa only [Traj, abs_sub_comm] using hraw
  have hrawJoint : Measurable (Function.uncurry
      (canonicalGeneratorForcingRawPositiveWindowClamped
        p c hM hT Traj U V hab)) := by
    exact (measurable_uncurry_projIcc_of_local_rpow_holder
              hab halpha hH (fun q hq => (hrawCont q hq).measurable) hholder)
  have hweightedJoint : Measurable (Function.uncurry
      (weightedGeneratorForcingPositiveWindowClamped
        p eta c hM hT Traj U V hab)) := by
    have hexp : Measurable (fun z : ℝ × ℝ => Real.exp (eta * z.2)) := by
      fun_prop
    exact hexp.mul hrawJoint
  refine ⟨alpha, H, D, halpha, halpha1, hH, hD, hrawCont, hholder,
    ?_, hrawJoint, hweightedJoint, ?_⟩
  · intro s hs x
    simpa only [Traj] using hrawBound s hs x
  · intro s hs x
    simp only [weightedGeneratorForcingPositiveWindowClamped,
      canonicalGeneratorForcingRawPositiveWindowClamped,
      Set.projIcc_of_mem hab hs]
    simpa only [u, v, Traj] using
      (canonicalGeneratorForcingRaw_exp_eq_weighted
        (eta := eta) (c := c) p hM hT Traj U V
          (hstripWindow s hs) x)
/-- Canonical pointwise data needed by the local exact-generator energy
consumer.  Besides the classical slices, this packages joint measurability
of the weighted population, slice measurability of the physical forcing,
and the ordinary material-time derivative at every point of the closed
positive window. -/
theorem wholeLineCauchyBUCMildFixedPoint_positive_window_pointwise_data
    (p : CMParams) {M T a b eta c : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
    IsClassicalSolution p T u v ∧
      (∀ s ∈ Set.Icc a b, ∀ x,
        coMovingPath c u s x ∈ Set.Icc (0 : ℝ) M) ∧
      (∀ s ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c u s)) ∧
      (∀ s ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c v s)) ∧
      Measurable (Function.uncurry
        (weightedPopulation eta (coMovingPath c u) U)) ∧
      (∀ s ∈ Set.Icc a b,
        AEStronglyMeasurable
          (weightedPopulation eta (coMovingPath c u) U s) volume) ∧
      (∀ s ∈ Set.Icc a b,
        AEStronglyMeasurable
          (weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V s) volume) ∧
      ∀ s ∈ Set.Icc a b, ∀ x,
        HasDerivAt
          (fun q => weightedPopulation eta (coMovingPath c u) U q x)
          (weightedPopulationT eta
            (coMovingMaterialTime c u) s x) s := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
  obtain ⟨hsol, huM, hu2, hv2⟩ :=
    wholeLineCauchyBUCMildFixedPoint_positive_window_slice_data
      (c := c) p hM hT ha hab hbT u₀ hsmall hstrip
  have hU2 : ContDiff ℝ 2 U := hreg.U_contDiff_two hTW
  have hV2 : ContDiff ℝ 2 V := hreg.V_contDiff_two hTW
  have hWjointCont : Continuous (fun z : ℝ × ℝ =>
      weightedPopulation eta (coMovingPath c u) U z.1 z.2) := by
    have heval : Continuous (fun q : WholeLineBUC × ℝ => q.1.1 q.2) := by
      fun_prop
    have hdynamic : Continuous (fun z : ℝ × ℝ =>
        (wholeLineBUCTrajectoryExtend hT Traj z.1).1
          (z.2 + c * z.1)) := by
      exact heval.comp (Continuous.prodMk
        ((wholeLineBUCTrajectoryExtend_continuous hT Traj).comp continuous_fst)
        (continuous_snd.add (continuous_const.mul continuous_fst)))
    have hwave : Continuous (fun z : ℝ × ℝ => U z.2) :=
      hreg.U_cont.comp continuous_snd
    have hexp : Continuous (fun z : ℝ × ℝ => Real.exp (eta * z.2)) := by
      fun_prop
    exact hexp.mul (hdynamic.sub hwave)
  have hWjoint : Measurable (Function.uncurry
      (weightedPopulation eta (coMovingPath c u) U)) := by
    exact hWjointCont.measurable
  have hWmeas : ∀ s ∈ Set.Icc a b,
      AEStronglyMeasurable
        (weightedPopulation eta (coMovingPath c u) U s) volume := by
    intro s hs
    exact hWjoint.of_uncurry_left.aestronglyMeasurable
  have hFmeas : ∀ s ∈ Set.Icc a b,
      AEStronglyMeasurable
        (weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V s) volume := by
    intro s hs
    exact (weightedGeneratorForcing_continuous_of_classical_slices
      p hsol (ha.trans_le hs.1) (hs.2.trans_lt hbT) hTW
        (hu2 s hs) (hv2 s hs) hU2 hV2).aestronglyMeasurable
  have hpoint : ∀ s ∈ Set.Icc a b, ∀ x,
      HasDerivAt
        (fun q => weightedPopulation eta (coMovingPath c u) U q x)
        (weightedPopulationT eta
          (coMovingMaterialTime c u) s x) s := by
    intro s hs x
    have hs0 : 0 < s := ha.trans_le hs.1
    have hsT : s < T := hs.2.trans_lt hbT
    let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0.le, hsT.le⟩
    have hjoint := wholeLineCauchyBUCMildFixedPoint_joint_hasFDerivAt_positive
      p hM hT u₀ hsmall zs hs0 hsT
        (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hstrip (x + c * s)
    apply weightedPopulation_time_hasDerivAt_of_joint
      (η := eta) (c := c) (u := u) (U := U)
    simpa only [u, Traj] using hjoint
  exact ⟨hsol, huM, hu2, hv2, hWjoint, hWmeas, hFmeas, hpoint⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem forcingTimeExponent_pos (p : CMParams) :
    0 < forcingTimeExponent p := by
  unfold forcingTimeExponent
  by_cases hm : p.m = 1
  · rw [if_pos hm]
    norm_num
  · rw [if_neg hm]
    have hm1 : 1 < p.m := lt_of_le_of_ne p.hm (Ne.symm hm)
    have hmin : 0 < min (1 : ℝ) (p.m - 1) :=
      lt_min zero_lt_one (by linarith)
    positivity
theorem forcingTimeExponent_le_half (p : CMParams) :
    forcingTimeExponent p ≤ 1 / 2 := by
  unfold forcingTimeExponent
  by_cases hm : p.m = 1
  · rw [if_pos hm]
  · rw [if_neg hm]
    have hmin : min (1 : ℝ) (p.m - 1) ≤ 1 := min_le_left _ _
    linarith
/-- On a unit time scale, every square-root modulus is also a modulus with
the natural forcing exponent. -/
theorem rpow_half_le_rpow_forcingTimeExponent
    (p : CMParams) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    d ^ (1 / 2 : ℝ) ≤ d ^ forcingTimeExponent p := by
  exact Real.rpow_le_rpow_of_exponent_ge' hd0 hd1
    (forcingTimeExponent_pos p).le
    (forcingTimeExponent_le_half p)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- On a unit-diameter window, a square-root modulus also gives the weaker
positive power used by the nonlinear forcing coefficients. -/
theorem uniform_forcingExponent_holder_of_sqrt_holder
    (p : CMParams) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b H : ℝ} {Z : ℝ → E}
    (hdiam : b - a ≤ 1) (hH : 0 ≤ H)
    (hsqrt : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖Z s - Z t‖ ≤ H * Real.sqrt |s - t|) :
    ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖Z s - Z t‖ ≤ H * |s - t| ^ forcingTimeExponent p := by
  intro s hs t ht
  have hd0 : 0 ≤ |s - t| := abs_nonneg _
  have hd1 : |s - t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  calc
    ‖Z s - Z t‖ ≤ H * Real.sqrt |s - t| := hsqrt s hs t ht
    _ = H * |s - t| ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
    _ ≤ H * |s - t| ^ forcingTimeExponent p :=
      mul_le_mul_of_nonneg_left
        (rpow_half_le_rpow_forcingTimeExponent p hd0 hd1) hH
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

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
 def naturalL2SpatialCutoff
    (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator f x
 theorem naturalL2SpatialCutoff_aestronglyMeasurable
    (n : ℕ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (naturalL2SpatialCutoff n f) volume := by
  exact hf.indicator measurableSet_Icc
 theorem naturalL2SpatialCutoff_sq_integrable
    (n : ℕ) {f : ℝ → ℝ}
    (hf2 : Integrable (fun x : ℝ => f x ^ 2) volume) :
    Integrable (fun x : ℝ => naturalL2SpatialCutoff n f x ^ 2) volume := by
  have hi := hf2.indicator (measurableSet_Icc :
    MeasurableSet (Set.Icc (-(n : ℝ)) (n : ℝ)))
  refine hi.congr (Eventually.of_forall fun x => ?_)
  simp only [naturalL2SpatialCutoff, Set.indicator_apply]
  split_ifs <;> simp
 theorem naturalL2SpatialCutoff_sub_sq_integral_le
    (n : ℕ) {f g : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hpoint : ∀ x ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      |f x - g x| ≤ B) :
    (∫ x : ℝ, (naturalL2SpatialCutoff n f x -
        naturalL2SpatialCutoff n g x) ^ 2) ≤
      (2 * n : ℝ) * B ^ 2 := by
  have heq :
      (∫ x : ℝ, (naturalL2SpatialCutoff n f x -
          naturalL2SpatialCutoff n g x) ^ 2) =
        ∫ x in Set.Icc (-(n : ℝ)) (n : ℝ),
          (f x - g x) ^ 2 := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [naturalL2SpatialCutoff, Set.indicator_apply]
      split_ifs <;> simp
  rw [heq]
  have hfgMeas : AEStronglyMeasurable
      (fun x : ℝ => (f x - g x) ^ 2) volume :=
    (hf.sub hg).pow 2
  have hfun : IntegrableOn (fun x : ℝ => (f x - g x) ^ 2)
      (Set.Icc (-(n : ℝ)) (n : ℝ)) volume := by
    refine Measure.integrableOn_of_bounded
      (s := Set.Icc (-(n : ℝ)) (n : ℝ)) (f := fun x : ℝ =>
        (f x - g x) ^ 2) (M := B ^ 2) ?_ hfgMeas ?_
    · simp [Real.volume_Icc]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hB).2 (hpoint x hx)
  have hconst : IntegrableOn (fun _x : ℝ => B ^ 2)
      (Set.Icc (-(n : ℝ)) (n : ℝ)) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  calc
    (∫ x in Set.Icc (-(n : ℝ)) (n : ℝ), (f x - g x) ^ 2) ≤
        ∫ _x in Set.Icc (-(n : ℝ)) (n : ℝ), B ^ 2 := by
      apply setIntegral_mono_on hfun hconst measurableSet_Icc
      intro x hx
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hB).2 (hpoint x hx)
    _ = (2 * n : ℝ) * B ^ 2 := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [ENNReal.toReal_ofReal (by linarith :
        (0 : ℝ) ≤ (n : ℝ) - -(n : ℝ))]
      simp only [smul_eq_mul]
      ring
 theorem wholeLineRealL2OfSqIntegrable_norm_sub_sq_natural
    (f g : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f volume)
    (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x : ℝ => f x ^ 2) volume)
    (hg2 : Integrable (fun x : ℝ => g x ^ 2) volume) :
    ‖wholeLineRealL2OfSqIntegrable f hf_meas hf2 -
        wholeLineRealL2OfSqIntegrable g hg_meas hg2‖ ^ 2 =
      ∫ x : ℝ, (f x - g x) ^ 2 := by
  let Zf := wholeLineRealL2OfSqIntegrable f hf_meas hf2
  let Zg := wholeLineRealL2OfSqIntegrable g hg_meas hg2
  have hrep : (((Zf - Zg : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => f x - g x) := by
    filter_upwards [Lp.coeFn_sub Zf Zg,
      wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hf2,
      wholeLineRealL2OfSqIntegrable_coe_ae g hg_meas hg2]
      with x hsub hf hg
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hf, hg]
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
    (Zf - Zg) (Zf - Zg) hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [Zf, Zg, pow_two] using hinner.symm
/-- A family with square-integrable slices and a uniform positive time
modulus on every compact spatial window has a strongly measurable canonical
`L²` realization.  This is a pointwise-cutoff construction; it assumes no
stronger exponential weight and no time continuity in the full `L²` norm. -/
theorem wholeLineRealL2Section_aestronglyMeasurable_of_local_holder
    {g : ℝ → ℝ → ℝ} {alpha : ℝ}
    (halpha : 0 < alpha)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (hlocal : ∀ n : ℕ, ∃ H : ℝ, 0 ≤ H ∧
      ∀ s t : ℝ, |s - t| ≤ 1 →
        ∀ x ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
          |g s x - g t x| ≤ H * |s - t| ^ alpha) :
    AEStronglyMeasurable
      (wholeLineRealL2Section g hg_meas hg2) volume := by
  let gc : ℕ → ℝ → ℝ → ℝ := fun n s =>
    naturalL2SpatialCutoff n (g s)
  have hgc_meas : ∀ n s, AEStronglyMeasurable (gc n s) volume :=
    fun n s => naturalL2SpatialCutoff_aestronglyMeasurable n (hg_meas s)
  have hgc2 : ∀ n s, Integrable (fun x : ℝ => gc n s x ^ 2) volume :=
    fun n s => naturalL2SpatialCutoff_sq_integrable n (hg2 s)
  have hcont : ∀ n, Continuous
      (wholeLineRealL2Section (gc n) (hgc_meas n) (hgc2 n)) := by
    intro n
    obtain ⟨H, hH, hmod⟩ := hlocal n
    apply wholeLineRealL2Section_continuous_of_integral_sub_sq_tendsto_zero
    intro t
    apply squeeze_zero'
    · exact Eventually.of_forall fun s => integral_nonneg fun _ => sq_nonneg _
    · filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1)]
        with s hs
      have hst : |s - t| ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        exact hs.le
      exact naturalL2SpatialCutoff_sub_sq_integral_le
        (B := H * |s - t| ^ alpha) n
        (mul_nonneg hH (Real.rpow_nonneg (abs_nonneg _) _))
        (hg_meas s) (hg_meas t) (fun x hx => hmod s t hst x hx)
    · have hbase : Tendsto (fun s : ℝ => |s - t| ^ alpha)
          (nhds t) (nhds 0) := by
        have hc : ContinuousAt (fun s : ℝ => |s - t| ^ alpha) t :=
          (continuousAt_id.sub continuousAt_const).abs.rpow_const
            (Or.inr halpha.le)
        simpa only [sub_self, abs_zero, Real.zero_rpow halpha.ne'] using hc.tendsto
      have hupper : Tendsto
          (fun s : ℝ => (2 * n : ℝ) *
            (H * |s - t| ^ alpha) ^ 2) (nhds t) (nhds 0) := by
        simpa only [mul_zero, zero_pow (by norm_num : 2 ≠ 0)] using
          (tendsto_const_nhds.mul
            ((tendsto_const_nhds.mul hbase).pow 2))
      exact hupper
  have hcut_tendsto : ∀ s, Tendsto
      (fun n => wholeLineRealL2Section (gc n) (hgc_meas n) (hgc2 n) s)
      atTop (nhds (wholeLineRealL2Section g hg_meas hg2 s)) := by
    intro s
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have hint : Tendsto (fun n => ∫ x : ℝ,
        (gc n s x - g s x) ^ 2) atTop (nhds 0) := by
      have hdom := tendsto_integral_of_dominated_convergence
        (F := fun n x => (gc n s x - g s x) ^ 2)
        (f := fun _x : ℝ => 0)
        (fun x : ℝ => g s x ^ 2)
        (fun n => ((hgc_meas n s).sub (hg_meas s)).pow 2)
        (hg2 s)
        (fun n => Eventually.of_forall fun x => by
          change |(gc n s x - g s x) ^ 2| ≤ g s x ^ 2
          rw [abs_sq]
          by_cases hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
          · simp [gc, naturalL2SpatialCutoff, hx, sq_nonneg]
          · simp [gc, naturalL2SpatialCutoff, hx])
        (Eventually.of_forall fun x => by
          rcases exists_nat_ge |x| with ⟨N, hN⟩
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_ge_atTop N] with n hn
          have hxabs : |x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
          have hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ) :=
            ⟨by linarith [neg_abs_le x], (le_abs_self x).trans hxabs⟩
          simp [gc, naturalL2SpatialCutoff, hx])
      simpa only [integral_zero] using hdom
    have hsq : Tendsto (fun n =>
        ‖wholeLineRealL2Section (gc n) (hgc_meas n) (hgc2 n) s -
          wholeLineRealL2Section g hg_meas hg2 s‖ ^ 2)
        atTop (nhds 0) := by
      exact hint.congr' (Eventually.of_forall fun n =>
        (wholeLineRealL2OfSqIntegrable_norm_sub_sq_natural
          (gc n s) (g s) (hgc_meas n s) (hg_meas s)
          (hgc2 n s) (hg2 s)).symm)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    have hsqrt' : Tendsto (fun n => Real.sqrt
        (‖wholeLineRealL2Section (gc n) (hgc_meas n) (hgc2 n) s -
          wholeLineRealL2Section g hg_meas hg2 s‖ ^ 2))
        atTop (nhds 0) := by
      have hsimpa := hsqrt; simp only [Real.sqrt_zero] at hsimpa ⊢; exact hsimpa
    exact hsqrt'.congr' (Eventually.of_forall fun n => by
      rw [Real.sqrt_sq (norm_nonneg _)])
  exact (stronglyMeasurable_of_tendsto atTop
    (fun n => (hcont n).stronglyMeasurable)
    (tendsto_pi_nhds.2 hcut_tendsto)).aestronglyMeasurable
/-- Clamp a locally Hölder family to a closed time window and realize all
of its exact `L²` slices by one strongly measurable Hilbert trajectory. -/
theorem exists_wholeLineRealL2_clamped_trajectory_of_local_holder
    {a b alpha C : ℝ} (hab : a ≤ b) (halpha : 0 < alpha)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable (f q) volume)
    (hf2 : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a b, (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hlocal : ∀ n : ℕ, ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        |s - t| ≤ 1 → ∀ x ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
          |f s x - f t x| ≤ H * |s - t| ^ alpha) :
    ∃ F : ℝ → WholeLineRealL2,
      AEStronglyMeasurable F volume ∧
      ∀ q ∈ Set.Icc a b,
        (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q) ∧
        ‖F q‖ ^ 2 ≤ C := by
  let proj : ℝ → ℝ := fun s => (Set.projIcc a b hab s).1
  let g : ℝ → ℝ → ℝ := fun s => f (proj s)
  have hproj_mem : ∀ s, proj s ∈ Set.Icc a b :=
    fun s => (Set.projIcc a b hab s).2
  have hg_meas : ∀ s, AEStronglyMeasurable (g s) volume :=
    fun s => hf_meas (proj s) (hproj_mem s)
  have hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume :=
    fun s => hf2 (proj s) (hproj_mem s)
  have hg_local : ∀ n : ℕ, ∃ H : ℝ, 0 ≤ H ∧
      ∀ s t : ℝ, |s - t| ≤ 1 →
        ∀ x ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
          |g s x - g t x| ≤ H * |s - t| ^ alpha := by
    intro n
    obtain ⟨H, hH, hmod⟩ := hlocal n
    refine ⟨H, hH, ?_⟩
    intro s t hst x hx
    have hprojDist : |proj s - proj t| ≤ |s - t| := by
      have hL := (LipschitzWith.projIcc hab).dist_le_mul s t
      have hsimpa := hL; simp only [NNReal.coe_one, one_mul, Real.dist_eq, proj] at hsimpa ⊢;
      exact hsimpa
    have hprojOne : |proj s - proj t| ≤ 1 := hprojDist.trans hst
    have hraw := hmod (proj s) (hproj_mem s) (proj t) (hproj_mem t)
      hprojOne x hx
    calc
      |g s x - g t x| ≤ H * |proj s - proj t| ^ alpha := by
        simpa only [g] using hraw
      _ ≤ H * |s - t| ^ alpha := by
        gcongr
  let F : ℝ → WholeLineRealL2 := wholeLineRealL2Section g hg_meas hg2
  refine ⟨F,
    wholeLineRealL2Section_aestronglyMeasurable_of_local_holder
      halpha hg_meas hg2 hg_local, ?_⟩
  intro q hq
  have hproj : proj q = q := by
    simpa only [proj] using congrArg Subtype.val (Set.projIcc_of_mem hab hq)
  have hrep := wholeLineRealL2Section_coe_ae g hg_meas hg2 q
  have hnorm := wholeLineRealL2Section_norm_sq g hg_meas hg2 q
  constructor
  · simpa only [F, g, hproj] using hrep
  · rw [show F q = wholeLineRealL2Section g hg_meas hg2 q from rfl,
      hnorm]
    simpa only [g, hproj] using hf_le q hq
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A uniform time modulus for the unweighted canonical forcing becomes a
local-in-space modulus for its exact-weight representative.  This is the
compact-space input used to construct a strongly measurable Hilbert
trajectory; no stronger exponential weight is introduced. -/
theorem weightedGeneratorForcingPositiveWindowClamped_local_holder
    (p : CMParams) {M T a b eta c alpha H : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hab : a ≤ b) (hH : 0 ≤ H)
    (Traj : WholeLineBUCTrajectory T) (U V : ℝ → ℝ)
    (hraw : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      |s - t| ≤ 1 →
        |canonicalGeneratorForcingRaw p c hM hT Traj U V s x -
            canonicalGeneratorForcingRaw p c hM hT Traj U V t x| ≤
          H * |s - t| ^ alpha) :
    ∀ n : ℕ, ∃ Hn : ℝ, 0 ≤ Hn ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        |s - t| ≤ 1 → ∀ x ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
          |weightedGeneratorForcingPositiveWindowClamped
                p eta c hM hT Traj U V hab s x -
              weightedGeneratorForcingPositiveWindowClamped
                p eta c hM hT Traj U V hab t x| ≤
            Hn * |s - t| ^ alpha := by
  intro n
  let Hn : ℝ := Real.exp (|eta| * (n : ℝ)) * H
  have hHn : 0 ≤ Hn :=
    mul_nonneg (Real.exp_nonneg _) hH
  refine ⟨Hn, hHn, ?_⟩
  intro s hs t ht hst x hx
  have hsproj : (Set.projIcc a b hab s : Set.Icc a b).1 = s := by
    simpa using congrArg Subtype.val (Set.projIcc_of_mem hab hs)
  have htproj : (Set.projIcc a b hab t : Set.Icc a b).1 = t := by
    simpa using congrArg Subtype.val (Set.projIcc_of_mem hab ht)
  have hxabs : |x| ≤ (n : ℝ) := (abs_le).2 ⟨hx.1, hx.2⟩
  have hetaMul : eta * x ≤ |eta| * (n : ℝ) := by
    calc
      eta * x ≤ |eta * x| := le_abs_self _
      _ = |eta| * |x| := abs_mul eta x
      _ ≤ |eta| * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hxabs (abs_nonneg eta)
  have hexp : Real.exp (eta * x) ≤ Real.exp (|eta| * (n : ℝ)) :=
    Real.exp_le_exp.mpr hetaMul
  have hraw' := hraw s hs t ht x hst
  simp only [weightedGeneratorForcingPositiveWindowClamped,
    canonicalGeneratorForcingRawPositiveWindowClamped,
    hsproj, htproj]
  rw [show
      Real.exp (eta * x) *
            canonicalGeneratorForcingRaw p c hM hT Traj U V s x -
          Real.exp (eta * x) *
            canonicalGeneratorForcingRaw p c hM hT Traj U V t x =
        Real.exp (eta * x) *
          (canonicalGeneratorForcingRaw p c hM hT Traj U V s x -
            canonicalGeneratorForcingRaw p c hM hT Traj U V t x) by
      ring,
    abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    Real.exp (eta * x) *
        |canonicalGeneratorForcingRaw p c hM hT Traj U V s x -
          canonicalGeneratorForcingRaw p c hM hT Traj U V t x| ≤
      Real.exp (eta * x) * (H * |s - t| ^ alpha) :=
        mul_le_mul_of_nonneg_left hraw' (Real.exp_nonneg _)
    _ ≤ Real.exp (|eta| * (n : ℝ)) * (H * |s - t| ^ alpha) :=
      mul_le_mul_of_nonneg_right hexp
        (mul_nonneg hH (Real.rpow_nonneg (abs_nonneg _) _))
    _ = Hn * |s - t| ^ alpha := by
      dsimp only [Hn]
      ring
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem solution
    (p : CMParams)
    {M T L a b Blog eta c D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hL0 : 0 < L) (hLa : L < a) (hab : a ≤ b) (hbT : b < T)
    (hdiam : b - a ≤ 1)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta)
    (heta_one : eta < 1) (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hMChi : MChi p ≤ M)
    (hlog : ∀ y, |deriv U y / U y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀.1 y - U y| ^ 2)) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    ∃ W X : ℝ → WholeLineRealL2, ∃ EW EWx HW HWx : ℝ,
      0 ≤ EW ∧ 0 ≤ EWx ∧ 0 ≤ HW ∧ 0 ≤ HWx ∧
      (∀ q ∈ Set.Icc a b,
        (((W q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedPopulation eta (coMovingPath c u) U q)) ∧
      (∀ q ∈ Set.Icc a b,
        (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedPopulationX eta (coMovingPath c u) U q)) ∧
      (∀ q ∈ Set.Icc a b, Integrable (fun x : ℝ =>
        weightedPopulationX eta (coMovingPath c u) U q x ^ 2)) ∧
      (∀ q ∈ Set.Icc a b, ‖W q‖ ≤ EW) ∧
      (∀ q ∈ Set.Icc a b, ‖X q‖ ≤ EWx) ∧
      ContinuousOn X (Set.Icc a b) ∧
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖W s - W t‖ ≤ HW *
          |s - t| ^ forcingTimeExponent p) ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖X s - X t‖ ≤ HWx *
          |s - t| ^ forcingTimeExponent p := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
  have hLb : L ≤ b := hLa.le.trans hab
  obtain ⟨hsol, huM, hu2, hv2, hWjoint, hWmeas, hFmeas, _hpoint⟩ :=
    wholeLineCauchyBUCMildFixedPoint_positive_window_pointwise_data
      (eta := eta) (c := c) p hM hT hL0 hLb hbT
        u₀ hsmall hstrip hTW hreg
  let E₀ : ℝ := ∫ y : ℝ,
    Real.exp (2 * eta * y) * |u₀.1 y - U y| ^ 2
  let B₀ : ℝ := Real.sqrt E₀
  have hE₀ : 0 ≤ E₀ := by
    dsimp only [E₀]
    exact integral_nonneg fun y =>
      mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hB₀ : 0 ≤ B₀ := Real.sqrt_nonneg _
  have hdata_energy :
      (∫ y : ℝ, Real.exp (2 * eta * y) * |u₀.1 y - U y| ^ 2) ≤
        B₀ ^ 2 := by
    dsimp only [B₀, E₀]
    rw [Real.sq_sqrt hE₀]
  obtain ⟨EW, hEW, hfullRaw⟩ :=
    exists_uniform_fullWeighted_mildFixedPoint_wave_value_hypotheses_finiteHorizon
      p hT heta heta_one hB₀ u₀ hsmall hTW hbound hreg hMChi
        hD hFD hB hUd hUdd hUddcont hflux hfluxd hflux_has
        hfluxd_cont hreact hreact_cont hgrad_int hdata_full hdata_energy
  have hfull : ∀ q ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |coMovingPath c u q x - U x| ^ 2) ∧
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |coMovingPath c u q x - U x| ^ 2) ≤ EW ^ 2 := by
    intro q hq
    simpa only [u, Traj, coMovingPath] using hfullRaw q hq
  have hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M := fun x =>
    ⟨(hTW.U_pos x).le, (hbound.le_MChi x).trans hMChi⟩
  have huC : ∀ q ∈ Set.Icc L b, IsCUnifBdd (coMovingPath c u q) := by
    intro q hq
    refine ⟨(hu2 q hq).continuous, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (huM q hq x).1]
    exact (huM q hq x).2
  have hUC : IsCUnifBdd U := by
    refine ⟨hreg.U_cont, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (hUM x).1]
    exact (hUM x).2
  have hforcing_exists : ∃ Cf : ℝ, 0 ≤ Cf ∧
      ∀ q ∈ Set.Icc L b,
        Integrable (fun x : ℝ =>
          weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V q x ^ 2) ∧
        (∫ x : ℝ, weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q x ^ 2) ≤ Cf := by
    by_cases hchi0 : p.χ = 0
    · let Cf : ℝ := reactionLip p.α M ^ 2 * EW ^ 2
      have hCf : 0 ≤ Cf := by
        dsimp only [Cf]
        positivity
      refine ⟨Cf, hCf, ?_⟩
      intro q hq
      have hqfull : q ∈ Set.Icc (0 : ℝ) T :=
        ⟨hL0.le.trans hq.1, hq.2.trans hbT.le⟩
      have hraw := weightedGeneratorForcing_chi_zero_l2_data
        p hchi0 (u := coMovingPath c u) (v := coMovingPath c v)
          (U := U) (V := V) hM (huC q hq) hUC (huM q hq) hUM
          (hfull q hqfull).1
      exact ⟨hraw.1, hraw.2.trans (by
        dsimp only [Cf]
        gcongr
        exact (hfull q hqfull).2)⟩
    · exact
        exists_uniform_weightedGeneratorForcing_square_bound_mildFixedPoint_wave
          p hM hT hL0 hLb hbT (show 0 ≤ Blog from hBlog) heta
            heta_one hetaCap u₀ hsmall hstrip hchi0 hc hTW hbound hreg
            hMChi hlog hD hFD hB hUd hUdd hUddcont hflux hfluxd
            hflux_has hfluxd_cont hreact hreact_cont hgrad_int hdata_full
  obtain ⟨Cf, hCf, hforcing⟩ := hforcing_exists
  obtain ⟨alpha, Hraw, Draw, halpha, _halpha1, hHraw, hDraw,
      hrawCont, hrawHolder, hrawBound, hrawJoint, hfJoint, hfactor⟩ :=
    exists_canonicalGeneratorForcingRaw_positive_window_natural_data
      p hM hT hL0 hLb hbT u₀ hsmall hstrip hTW hbound hreg hMChi
        hFD hfluxd
  let raw : ℝ → ℝ → ℝ :=
    canonicalGeneratorForcingRawPositiveWindowClamped
      p c hM hT Traj U V hLb
  let f : ℝ → ℝ → ℝ :=
    weightedGeneratorForcingPositiveWindowClamped
      p eta c hM hT Traj U V hLb
  have hf_meas : ∀ q ∈ Set.Icc L b,
      AEStronglyMeasurable (f q) volume := by
    intro q hq
    exact hfJoint.of_uncurry_left.aestronglyMeasurable
  have hf_sq : ∀ q ∈ Set.Icc L b,
      Integrable (fun x : ℝ => f q x ^ 2) volume := by
    intro q hq
    refine (hforcing q hq).1.congr (Eventually.of_forall fun x => ?_)
    have heq := hfactor q hq x
    simpa only [f, Traj] using congrArg (fun z : ℝ => z ^ 2) heq.symm
  have hf_le : ∀ q ∈ Set.Icc L b,
      (∫ x : ℝ, f q x ^ 2) ≤ Cf := by
    intro q hq
    have hqf := (hforcing q hq).2
    rw [show (∫ x : ℝ, f q x ^ 2) =
        ∫ x : ℝ, weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q x ^ 2 by
      apply integral_congr_ae
      filter_upwards with x
      have heq := hfactor q hq x
      simpa only [f, u, v, Traj] using congrArg (fun z : ℝ => z ^ 2) heq]
    exact hqf
  have hf_local : ∀ n : ℕ, ∃ Hn : ℝ, 0 ≤ Hn ∧
      ∀ s ∈ Set.Icc L b, ∀ t ∈ Set.Icc L b,
        |s - t| ≤ 1 → ∀ x ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
          |f s x - f t x| ≤ Hn * |s - t| ^ alpha := by
    simpa only [f, Traj] using
      (weightedGeneratorForcingPositiveWindowClamped_local_holder
        p hM hT hLb hHraw Traj U V hrawHolder)
  obtain ⟨Faux, hFauxTime, hFauxData⟩ :=
    exists_wholeLineRealL2_clamped_trajectory_of_local_holder
      hLb halpha hf_meas hf_sq hf_le hf_local
  have hFauxRep : ∀ q ∈ Set.Icc L b,
      (((Faux q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q) :=
    fun q hq => (hFauxData q hq).1
  let KF : ℝ := Real.sqrt Cf
  have hKF : 0 ≤ KF := Real.sqrt_nonneg _
  have hFauxNorm : ∀ q ∈ Set.Icc L b, ‖Faux q‖ ≤ KF := by
    intro q hq
    have hsq := (hFauxData q hq).2
    have hsqCf : ‖Faux q‖ ^ 2 ≤ KF ^ 2 := by
      rw [show KF ^ 2 = Cf by exact Real.sq_sqrt hCf]
      exact hsq
    exact (sq_le_sq₀ (norm_nonneg _) hKF).mp hsqCf
  have hWsq : ∀ q ∈ Set.Icc L b, Integrable (fun x : ℝ =>
      weightedPopulation eta (coMovingPath c u) U q x ^ 2) := by
    intro q hq
    exact weightedPopulation_sq_integrable_of_weighted_difference
      (hfull q ⟨hL0.le.trans hq.1, hq.2.trans hbT.le⟩).1
  have hscalarRestart : ∀ q ∈ Set.Ioc L b, ∀ x,
      weightedPopulation eta (coMovingPath c u) U q x =
        weightedMovingHeatEta eta c (q - L)
            (weightedPopulation eta (coMovingPath c u) U L) x +
          weightedMovingHeatValueHistory eta c L q f x := by
    intro q hq x
    have hLq : L < q := hq.1
    have hrawRestart :=
      wholeLineCauchyBUCMildFixedPoint_weighted_generator_restart
        (eta := eta) p hM hT hL0 hLq (hq.2.trans_lt hbT) u₀ hsmall
          (theta := (1 / 2 : ℝ)) (zeta := (1 / 4 : ℝ))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hstrip hTW hbound hreg hD (show 0 ≤ E from by
            exact le_trans (abs_nonneg (deriv (deriv U) 0)) (hUdd 0))
          hUd hUdd hUddcont x
    change weightedPopulation eta (coMovingPath c u) U q x = _
    rw [show weightedPopulation eta (coMovingPath c u) U q x =
        weightedMovingHeatEta eta c (q - L)
            (weightedPopulation eta (coMovingPath c u) U L) x +
          ∫ s in L..q, weightedMovingHeatEta eta c (q - s)
            (weightedGeneratorForcing p eta
              (coMovingPath c u) (coMovingPath c v) U V s) x by
      simpa only [u, v, Traj] using hrawRestart]
    congr 1
    unfold weightedMovingHeatValueHistory
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume L, Measure.ae_ne volume q]
      with s hsL hsq hs
    rw [Set.uIoc_of_le hLq.le] at hs
    have hsIcc : s ∈ Set.Icc L b :=
      ⟨hs.1.le, hs.2.trans hq.2⟩
    rw [show f s = weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V s by
      funext y
      simpa only [f, u, v, Traj] using hfactor s hsIcc y]
  have hactualAux : ∀ q ∈ Set.Icc a b,
      wholeLineRealL2Total
          (weightedPopulation eta (coMovingPath c u) U q) =
        weightedMovingHeatFullGeneratorCandidate eta c L
          (wholeLineRealL2Total
            (weightedPopulation eta (coMovingPath c u) U L))
          Faux q := by
    have hall :=
      weightedMovingHeatFullGeneratorCandidate_eq_on_window_of_pointwise_restart_bounded_measurable
        (eta := eta) (c := c) (a := L) (r := b) (Cf := Cf) (F := Faux)
        hCf hWjoint hfJoint hWsq hf_sq hf_le hFauxRep hFauxTime
        (fun q hq => Eventually.of_forall (hscalarRestart q hq))
    exact fun q hq => hall q ⟨hLa.le.trans hq.1, hq.2⟩
  let W : ℝ → WholeLineRealL2 := fun q => wholeLineRealL2Total
    (weightedPopulation eta (coMovingPath c u) U q)
  have hWrep : ∀ q ∈ Set.Icc a b,
      (((W q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulation eta (coMovingPath c u) U q) := by
    intro q hq
    exact wholeLineRealL2Total_coe_ae _
      (hWmeas q ⟨hLa.le.trans hq.1, hq.2⟩)
      (hWsq q ⟨hLa.le.trans hq.1, hq.2⟩)
  have hWnorm : ∀ q ∈ Set.Icc a b, ‖W q‖ ≤ EW := by
    intro q hq
    have hraw := wholeLineRealL2Total_norm_le_sqrt_of_integral_sq_le
      (C := EW ^ 2) (sq_nonneg EW)
      (hWmeas q ⟨hLa.le.trans hq.1, hq.2⟩)
      (hWsq q ⟨hLa.le.trans hq.1, hq.2⟩)
      (by
        have hqfull := (hfull q
          ⟨hL0.le.trans (hLa.le.trans hq.1), hq.2.trans hbT.le⟩).2
        convert hqfull using 1
        apply integral_congr_ae
        filter_upwards with x
        unfold weightedPopulation coMovingPath
        rw [mul_pow, sq_abs]
        congr 1
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring)
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hEW] using hraw
  have hhist : ∀ q : ℝ, AEStronglyMeasurable
      (fun s => weightedMovingHeatL2Semigroup eta c (q - s) (Faux s))
      (volume.restrict (Set.Icc L b)) := by
    intro q
    exact
      weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_aestronglyMeasurable
      (eta := eta) (c := c) (tau := q) (a := L) (r := b) hFauxTime
  obtain ⟨HW, hHW, hWsqrt⟩ :=
    exists_weightedMovingHeatFullGeneratorCandidate_uniform_sqrt_holder
      hLa hab hKF hEW
      (wholeLineRealL2Total
        (weightedPopulation eta (coMovingPath c u) U L))
      (fun q hq => hFauxNorm q hq) hhist
      (fun q hq => by
        rw [← hactualAux q hq]
        exact hWnorm q hq)
  have hWsqrtActual : ∀ s ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b,
      ‖W s - W q‖ ≤ HW * Real.sqrt |s - q| := by
    intro s hs q hq
    dsimp only [W]
    rw [hactualAux s hs, hactualAux q hq]
    exact hWsqrt s hs q hq
  have hWmod : ∀ s ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b,
      ‖W s - W q‖ ≤ HW * |s - q| ^ forcingTimeExponent p := by
    exact uniform_forcingExponent_holder_of_sqrt_holder
      p hdiam hHW hWsqrtActual
  have hWderiv : ∀ q ∈ Set.Icc a b, ∀ x,
      HasDerivAt
        (weightedPopulation eta (coMovingPath c u) U q)
        (weightedPopulationX eta (coMovingPath c u) U q x) x := by
    intro q hq x
    exact weightedPopulation_space_hasDerivAt
      ((hu2 q ⟨hLa.le.trans hq.1, hq.2⟩).differentiable (by norm_num) x)
      ((hreg.U_contDiff_two hTW).differentiable (by norm_num) x)
  have hraw_meas : ∀ q ∈ Set.Ioc L b,
      AEStronglyMeasurable (raw q) volume := by
    intro q hq
    exact hrawJoint.of_uncurry_left.aestronglyMeasurable
  have hraw_bound : ∀ q ∈ Set.Ioc L b, ∀ y, |raw q y| ≤ Draw := by
    intro q hq y
    simpa only [raw, Traj,
      canonicalGeneratorForcingRawPositiveWindowClamped,
      Set.projIcc_of_mem hLb ⟨hq.1.le, hq.2⟩] using
        hrawBound q ⟨hq.1.le, hq.2⟩ y
  have hfactor' : ∀ q ∈ Set.Ioc L b, ∀ y,
      f q y = Real.exp (eta * y) * raw q y := by
    intro q hq y
    rfl
  obtain ⟨X, EWx, HWx, hEWx, hHWx, hXcont, hXrep, hWx2,
      hXnorm, _hXsqrt, hXmod, _hXintegralMod⟩ :=
    exists_weightedMovingHeatFullGradientCandidate_natural_closed_window
      p hLa hab hdiam halpha hCf hDraw
      (hWmeas L ⟨le_rfl, hLb⟩) (hWsq L ⟨le_rfl, hLb⟩)
      (fun q hq => hscalarRestart q ⟨hLa.trans_le hq.1, hq.2⟩)
      hWderiv hf_meas hf_sq hf_le hf_local hfJoint
      hraw_meas hraw_bound hfactor'
  exact ⟨W, X, EW, EWx, HW, HWx, hEW, hEWx, hHW, hHWx,
    hWrep, hXrep, hWx2, hWnorm, hXnorm, hXcont, hWmod, hXmod⟩
