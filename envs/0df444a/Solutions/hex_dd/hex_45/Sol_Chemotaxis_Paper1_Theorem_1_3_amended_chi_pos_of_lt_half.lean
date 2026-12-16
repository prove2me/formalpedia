-- Prove2me | solution 1 for Chemotaxis.Paper1.Theorem_1_3_amended_chi_pos_of_lt_half
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:41:47.74734+00:00
-- url     : https://prove2.me/submissions/711ed6af-354e-43ac-a76d-8c49dde18a80

import Definitions.hex_24.hex_e4.Def_Chemotaxis_Paper1_Theorem12MovingFrameEnergyBounds
import Definitions.hex_38.hex_3f.Def_Chemotaxis_Paper1_WholeLineCauchyLeftTailTransfer
import Definitions.hex_f6.hex_ec.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDuhamel
import Definitions.hex_dd.hex_11.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGlobalH0
import Definitions.hex_36.hex_ae.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGlobalStrictPositivityNatural
import Definitions.hex_b4.hex_71.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGradientGlobal
import Mathlib
import Theorems.hex_61.hex_28.Thm_Chemotaxis_Paper1_bounded_solution_unique_of_iteratedDeriv_two_eq
import Theorems.hex_bb.hex_c3.Thm_Chemotaxis_Paper1_exists_bound_capWeighted_coMoving_bucMildPicardFrom_differenceL2_le_damped
import Theorems.hex_ce.hex_1c.Thm_Chemotaxis_Paper1_exists_eventual_chiPos_halfLine_ceiling
import Theorems.hex_14.hex_84.Thm_Chemotaxis_Paper1_exists_eventual_chiPos_halfLine_floor
import Theorems.hex_8a.hex_83.Thm_Chemotaxis_Paper1_uniformMovingFrameConvergence_of_weightedL2_of_spatialModulus_of_leftTail
import Theorems.hex_59.hex_79.Thm_Chemotaxis_Paper1_waveStaticNaturalData_of_wave
import Theorems.hex_60.hex_74.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Ico
import Theorems.hex_7c.hex_b2.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_weightedEnergy_regularHypotheses_natural
import Theorems.hex_b7.hex_f0.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiPos_scaled
import Theorems.hex_08.hex_5b.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_exists_chiPos_plateau_window
import Theorems.hex_f1.hex_75.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_exists_compatible_lowerBarrierPlateau_seed_at_time_chi_pos
import Theorems.hex_31.hex_f4.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_weightedEnergy_deriv_le_common_of_target_bound_chi_pos_natural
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
namespace Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
lemma kappa_nonneg_of_two_le {c : ℝ} (hc : 2 ≤ c) :
    0 ≤ kappa c := by
  rcases lt_or_eq_of_le hc with h | h
  · exact (kappa_pos_of_two_lt h).le
  · subst h; simp [kappa]; norm_num
lemma cStarStar_ge_two (p : CMParams) :
    2 ≤ cStarStar p := by
  unfold cStarStar
  set a : ℝ := |p.χ| ^ (1 / 6 : ℝ)
  have ha : 0 ≤ a := by positivity
  have hpos : 0 < 1 + a := by linarith
  have hmul : 2 * (1 + a) ≤ (1 + a + 1 / (1 + a)) * (1 + a) := by
    field_simp [ne_of_gt hpos]
    nlinarith [sq_nonneg a]
  exact le_of_mul_le_mul_right hmul hpos
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem WeightedL2InitialCloseness.refl
    (η : ℝ) (U : ℝ → ℝ) :
    WeightedL2InitialCloseness η U U := by
  simp [WeightedL2InitialCloseness]
/-- Variant of `WeightedL2InitialCloseness.of_integrand_exp_bounds` where the
right-tail domination is only required eventually.  The left exponential bound
absorbs the finite interval before the eventual right tail. -/
theorem WeightedL2InitialCloseness.of_left_exp_bound_eventual_right_exp_bound
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    {u₀ U : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable
      (fun x : ℝ => Real.exp (2 * η * x) * |u₀ x - U x| ^ 2) volume)
    (hleft :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ,
        ‖Real.exp (2 * η * x) * |u₀ x - U x| ^ 2‖ ≤
          A * Real.exp (2 * η * x))
    (hright :
      ∃ R B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, R < x →
        ‖Real.exp (2 * η * x) * |u₀ x - U x| ^ 2‖ ≤
          B * Real.exp (-δ * x)) :
    WeightedL2InitialCloseness η u₀ U := by
  rcases hleft with ⟨A, hA, hleft⟩
  rcases hright with ⟨R, B, hB, hright⟩
  let f : ℝ → ℝ := fun x => Real.exp (2 * η * x) * |u₀ x - U x| ^ 2
  have hleft_int : IntegrableOn f (Set.Iic R) := by
    have hdom : IntegrableOn (fun x : ℝ => A * Real.exp (2 * η * x))
        (Set.Iic R) :=
      (integrableOn_exp_mul_Iic (by linarith : (0 : ℝ) < 2 * η) R).const_mul A
    refine hdom.mono' (show AEStronglyMeasurable f (volume.restrict (Set.Iic R)) from
      hmeas.restrict) (Filter.Eventually.of_forall fun x => ?_)
    dsimp [f]
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hA (Real.exp_nonneg _))] using hleft x
  have hright_int : IntegrableOn f (Set.Ioi R) := by
    have hdom : IntegrableOn (fun x : ℝ => B * Real.exp (-δ * x))
        (Set.Ioi R) :=
      (integrableOn_exp_mul_Ioi (by linarith : -δ < (0 : ℝ)) R).const_mul B
    refine hdom.mono' (show AEStronglyMeasurable f (volume.restrict (Set.Ioi R)) from
      hmeas.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [f]
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hB (Real.exp_nonneg _))] using hright x hx
  have hcover : Set.Iic R ∪ Set.Ioi R = (Set.univ : Set ℝ) := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact le_or_gt x R
  unfold WeightedL2InitialCloseness
  change Integrable f
  rw [← MeasureTheory.integrableOn_univ, ← hcover]
  exact hleft_int.union hright_int
theorem weightedL2_integrand_norm_le_of_abs_sub_le
    {η A : ℝ} {u₀ U : ℝ → ℝ} (hA : 0 ≤ A) {x : ℝ}
    (habs : |u₀ x - U x| ≤ A) :
    ‖Real.exp (2 * η * x) * |u₀ x - U x| ^ 2‖ ≤
      A ^ 2 * Real.exp (2 * η * x) := by
  have hsq : |u₀ x - U x| ^ 2 ≤ A ^ 2 := by
    nlinarith [habs, abs_nonneg (u₀ x - U x)]
  calc
    ‖Real.exp (2 * η * x) * |u₀ x - U x| ^ 2‖
        = Real.exp (2 * η * x) * |u₀ x - U x| ^ 2 := by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
    _ ≤ Real.exp (2 * η * x) * A ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)
    _ = A ^ 2 * Real.exp (2 * η * x) := by ring
theorem weightedL2_integrand_norm_le_of_abs_sub_le_exp
    {η β B : ℝ} {u₀ U : ℝ → ℝ} (hB : 0 ≤ B) {x : ℝ}
    (habs : |u₀ x - U x| ≤ B * Real.exp (-β * x)) :
    ‖Real.exp (2 * η * x) * |u₀ x - U x| ^ 2‖ ≤
      B ^ 2 * Real.exp (-(2 * (β - η)) * x) := by
  have hA_nonneg : 0 ≤ B * Real.exp (-β * x) :=
    mul_nonneg hB (Real.exp_nonneg _)
  have hbasic :=
    weightedL2_integrand_norm_le_of_abs_sub_le
      (η := η) (A := B * Real.exp (-β * x))
      (u₀ := u₀) (U := U) hA_nonneg habs
  calc
    ‖Real.exp (2 * η * x) * |u₀ x - U x| ^ 2‖
        ≤ (B * Real.exp (-β * x)) ^ 2 * Real.exp (2 * η * x) := hbasic
    _ = B ^ 2 * (Real.exp (-β * x) *
        Real.exp (-β * x) * Real.exp (2 * η * x)) := by ring
    _ = B ^ 2 * (Real.exp ((-β * x) + (-β * x)) *
        Real.exp (2 * η * x)) := by rw [Real.exp_add]
    _ = B ^ 2 * Real.exp ((-β * x) + (-β * x) + 2 * η * x) := by
      rw [← Real.exp_add]
    _ = B ^ 2 * Real.exp (-(2 * (β - η)) * x) := by
      congr 1
      ring_nf
theorem IsTravelingWave.strictlyPositiveAtLeft
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) :
    StrictlyPositiveAtLeft U := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  have hnhds : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 (1 : ℝ) :=
    Ioi_mem_nhds (by norm_num)
  filter_upwards [hTW.lim_neg_inf.1 hnhds] with x hx
  exact le_of_lt hx
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem HasStrictWaveUpperTailBound.hasWaveUpperTailBound
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasStrictWaveUpperTailBound p c U) :
    HasWaveUpperTailBound p c U := by
  intro x
  exact ⟨(h x).1, (h x).2.le⟩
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
theorem HasStrictWaveUpperTailBound.isBddFun
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasStrictWaveUpperTailBound p c U) :
    IsBddFun U :=
  h.hasWaveUpperTailBound.isBddFun
theorem HasWaveUpperTailBound.abs_sub_le_two_MChi
    {p : CMParams} {c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h₁ : HasWaveUpperTailBound p c U₁)
    (h₂ : HasWaveUpperTailBound p c U₂) (x : ℝ) :
    |U₂ x - U₁ x| ≤ 2 * MChi p := by
  have hM_pos : 0 < MChi p :=
    lt_of_lt_of_le (h₁.pos x) (h₁.le_MChi x)
  rw [abs_sub_le_iff]
  constructor <;> linarith [h₁.pos x, h₂.pos x, h₁.le_MChi x, h₂.le_MChi x, hM_pos]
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
/-- V = frozenElliptic p U for any traveling wave with bounded V, V'.

This is the application of `bounded_solution_unique_of_iteratedDeriv_two_eq`
to W := V - frozenElliptic p U, which satisfies W'' = W (from the V-ODE).
Boundedness of V and V' (signal bounds) gives boundedness of W and W',
forcing W ≡ 0. -/
theorem IsTravelingWave.V_eq_frozenElliptic
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hU_cont : Continuous U)
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hV_bdd : ∃ M : ℝ, ∀ x, |V x| ≤ M)
    (hV'_bdd : ∃ M : ℝ, ∀ x, |deriv V x| ≤ M) :
    V = frozenElliptic p U := by
  have hU_bdd : IsCUnifBdd U := hbound.isCUnifBdd_of_continuous hU_cont
  have hU_nn : ∀ x, 0 ≤ U x := fun x => (hbound.pos x).le
  -- W := V - frozenElliptic p U
  set W : ℝ → ℝ := fun x => V x - frozenElliptic p U x with hW_def
  have hFE_diff : Differentiable ℝ (frozenElliptic p U) :=
    frozenElliptic_differentiable p hU_bdd hU_nn
  have hW_diff : Differentiable ℝ W :=
    fun x => (hV_diff x).sub (hFE_diff x)
  -- For deriv W = deriv V - deriv (frozenElliptic):
  have hderivW_eq : deriv W = fun x => deriv V x - deriv (frozenElliptic p U) x := by
    funext x
    have hV_at : HasDerivAt V (deriv V x) x := (hV_diff x).hasDerivAt
    have hFE_at : HasDerivAt (frozenElliptic p U) (deriv (frozenElliptic p U) x) x :=
      (hFE_diff x).hasDerivAt
    exact (hV_at.sub hFE_at).deriv
  have hW'_diff : Differentiable ℝ (deriv W) := by
    rw [hderivW_eq]
    exact fun x => (hV_deriv_diff x).sub
      (frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
  -- W satisfies W'' = W (from both V and frozenElliptic solving V'' - V + U^γ = 0)
  have hW_eq : ∀ x, deriv (deriv W) x = W x := by
    intro x
    rw [hderivW_eq]
    have h1 : HasDerivAt (deriv V) (deriv (deriv V) x) x :=
      (hV_deriv_diff x).hasDerivAt
    have h2 : HasDerivAt (deriv (frozenElliptic p U))
        (deriv (deriv (frozenElliptic p U)) x) x :=
      (frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x).hasDerivAt
    have h_sub_at : HasDerivAt (fun y => deriv V y - deriv (frozenElliptic p U) y)
        (deriv (deriv V) x - deriv (deriv (frozenElliptic p U)) x) x := h1.sub h2
    rw [h_sub_at.deriv]
    have hiD2V : iteratedDeriv 2 V x = deriv (deriv V) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hiD2FE : iteratedDeriv 2 (frozenElliptic p U) x =
        deriv (deriv (frozenElliptic p U)) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hode_V := hTW.ode_V x
    have hode_FE := frozenElliptic_iteratedDeriv_two_eq p hU_bdd hU_nn x
    rw [hiD2V] at hode_V
    rw [hiD2FE] at hode_FE
    change deriv (deriv V) x - deriv (deriv (frozenElliptic p U)) x =
      V x - frozenElliptic p U x
    linarith
  -- frozenElliptic and its derivative bounded by MChi^γ (Lemma 5.1 signal)
  have hsignal := Lemma_5_1_signal_bound_for_frozenElliptic p hU_bdd hbound
  have hFE_bdd : ∃ M : ℝ, ∀ x, |frozenElliptic p U x| ≤ M :=
    ⟨(MChi p) ^ p.γ, fun x => (hsignal x).1⟩
  have hFE'_bdd : ∃ M : ℝ, ∀ x, |deriv (frozenElliptic p U) x| ≤ M :=
    ⟨(MChi p) ^ p.γ, fun x => (hsignal x).2⟩
  obtain ⟨MV, hMV⟩ := hV_bdd
  obtain ⟨MFE, hMFE⟩ := hFE_bdd
  have hW_bdd : ∃ M : ℝ, ∀ x, |W x| ≤ M := ⟨MV + MFE, fun x => by
    have h1 : |W x| ≤ |V x| + |frozenElliptic p U x| := by
      rw [hW_def]; exact abs_sub _ _
    linarith [hMV x, hMFE x]⟩
  obtain ⟨MV', hMV'⟩ := hV'_bdd
  obtain ⟨MFE', hMFE'⟩ := hFE'_bdd
  have hW'_bdd : ∃ M : ℝ, ∀ x, |deriv W x| ≤ M := ⟨MV' + MFE', fun x => by
    rw [hderivW_eq]
    have h1 : |deriv V x - deriv (frozenElliptic p U) x| ≤
      |deriv V x| + |deriv (frozenElliptic p U) x| := abs_sub _ _
    linarith [hMV' x, hMFE' x]⟩
  have hW_zero : ∀ x, W x = 0 :=
    bounded_solution_unique_of_iteratedDeriv_two_eq hW_diff hW'_diff hW_eq hW_bdd hW'_bdd
  funext x
  have := hW_zero x
  simp [hW_def] at this
  linarith
/-- Helper for elliptic regularity bridge: if V is differentiable everywhere
and V' is differentiable everywhere AND V satisfies the iteratedDeriv ODE,
then V is C² classically and matches frozenElliptic.

This isolates the regularity hypothesis to just V_diff + V_deriv_diff
(provided by TravelingWaveRegularity). The actual ODE bootstrap of these
from continuity + ode is the missing piece. -/
theorem V_eq_frozenElliptic_under_C2
    (p : CMParams) {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hU_cont : Continuous U)
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hV_bdd : ∃ M : ℝ, ∀ x, |V x| ≤ M)
    (hV_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv V x| ≤ M) :
    V = frozenElliptic p U :=
  IsTravelingWave.V_eq_frozenElliptic hTW hbound hU_cont
    (fun x => hV_diff x) (fun x => hV_deriv_diff x) hV_bdd hV_deriv_bdd
/-- TravelingWaveRegularity provides everything V_eq_frozenElliptic needs.
This is the cleanest bridge from the regularity hypothesis to V = frozenElliptic. -/
theorem V_eq_frozenElliptic_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V) :
    V = frozenElliptic p U := by
  have hV_bdd : ∃ M : ℝ, ∀ x, |V x| ≤ M :=
    ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).1⟩
  have hV_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv V x| ≤ M :=
    ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).2⟩
  exact V_eq_frozenElliptic_under_C2 p hTW hbound hreg.U_cont
    (fun x => hreg.V_diff x) (fun x => hreg.V_deriv_diff x) hV_bdd hV_deriv_bdd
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
theorem StableWaveParameterRegime.positive_branch_of_chi_nonneg
    {p : CMParams} (h : StableWaveParameterRegime p) (hχ_nonneg : 0 ≤ p.χ) :
    p.χ < chiStar p ∧ p.α = p.m + p.γ - 1 := by
  rcases h with hneg | hpos
  · linarith
  · exact ⟨hpos.2.1, hpos.2.2⟩
theorem stabilitySpeedBaseline_eq_cStarStar (p : CMParams) :
    stabilitySpeedBaseline p = cStarStar p := by
  simp [stabilitySpeedBaseline, cStarStar, one_div]
theorem two_le_stabilitySpeedBaseline (p : CMParams) :
    2 ≤ stabilitySpeedBaseline p := by
  rw [stabilitySpeedBaseline_eq_cStarStar]
  exact cStarStar_ge_two p
theorem two_lt_of_stabilitySpeedBaseline_lt
    {p : CMParams} {threshold : ℝ → ℝ} {c : ℝ}
    (hlower : stabilitySpeedBaseline p ≤ threshold p.χ)
    (hc : threshold p.χ < c) :
    2 < c :=
  lt_of_le_of_lt (two_le_stabilitySpeedBaseline p) (lt_of_le_of_lt hlower hc)
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
namespace Chemotaxis.Paper1
theorem cStarStarWitness_asymptotic (p : CMParams) :
    StabilitySpeedThresholdFamilyAsymptotic p (cStarStarWitness p) := by
  refine ⟨1, one_pos, 1, one_pos, ?_⟩
  intro χ _hχ
  have hpow_nonneg : 0 ≤ |χ| ^ (1 / 6 : ℝ) := Real.rpow_nonneg (abs_nonneg χ) _
  have : cStarStarWitness p χ - (p.γ + p.γ⁻¹) = |χ| ^ (1 / 6 : ℝ) := by
    unfold cStarStarWitness; ring
  rw [this, abs_of_nonneg hpow_nonneg, one_mul]
theorem stabilitySpeedBaseline_le_cStarStarWitness (p : CMParams) :
    stabilitySpeedBaseline p ≤ cStarStarWitness p p.χ := by
  have hpow_nonneg : 0 ≤ |p.χ| ^ (1 / 6 : ℝ) := Real.rpow_nonneg (abs_nonneg p.χ) _
  have hden_pos : 0 < 1 + |p.χ| ^ (1 / 6 : ℝ) := by linarith
  have hinv_le_one : (1 + |p.χ| ^ (1 / 6 : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith)
  -- `γ + γ⁻¹ ≥ 2` from AM–GM (γ ≥ 1 > 0)
  have hγ_pos : 0 < p.γ := lt_of_lt_of_le one_pos p.hγ
  have hγinv_pos : 0 < p.γ⁻¹ := inv_pos.mpr hγ_pos
  have hγ_mul : p.γ * p.γ⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hγ_pos)
  have hge_two : (2 : ℝ) ≤ p.γ + p.γ⁻¹ := by
    nlinarith [sq_nonneg (p.γ - 1), hγ_mul, hγ_pos]
  unfold stabilitySpeedBaseline cStarStarWitness
  -- reduces to `1 + (1+t)⁻¹ ≤ γ + γ⁻¹` after cancelling `t = |χ|^{1/6}`
  nlinarith [hinv_le_one, hge_two]
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Chemotaxis.PDE.ResolventEstimate
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- A right-tail asymptotic at rate `κ₁` gives an eventual pointwise
exponential error bound against the leading tail `exp (-κx)`. -/
theorem HasWaveRightTailAsymptotic.eventually_abs_sub_exp_le
    {c κ₁ : ℝ} {U : ℝ → ℝ}
    (h : HasWaveRightTailAsymptotic c κ₁ U) :
    ∀ᶠ x in atTop,
      |U x - Real.exp (-(kappa c) * x)| ≤ Real.exp (-κ₁ * x) := by
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds _ zero_lt_one
  filter_upwards [h.eventually hball] with x hx
  set e : ℝ := Real.exp (-(kappa c * x))
  set r : ℝ := U x / e - 1
  have he_pos : 0 < e := by
    dsimp [e]
    exact Real.exp_pos _
  have hxle :
      |Real.exp ((κ₁ - kappa c) * x) * r| ≤ (1 : ℝ) := by
    have hxlt :
        ‖Real.exp ((κ₁ - kappa c) * x) *
            (U x / Real.exp (-(kappa c * x)) - 1)‖ < (1 : ℝ) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    exact le_of_lt (by simpa [Real.norm_eq_abs, e, r] using hxlt)
  have hprod : Real.exp ((κ₁ - kappa c) * x) * |r| ≤ (1 : ℝ) := by
    simpa [abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using hxle
  have hr : |r| ≤ Real.exp (-(κ₁ - kappa c) * x) := by
    calc
      |r| =
          (Real.exp ((κ₁ - kappa c) * x))⁻¹ *
            (Real.exp ((κ₁ - kappa c) * x) * |r|) := by
            field_simp [Real.exp_ne_zero]
      _ ≤ (Real.exp ((κ₁ - kappa c) * x))⁻¹ * 1 := by
        exact mul_le_mul_of_nonneg_left hprod
          (inv_nonneg.mpr (Real.exp_nonneg _))
      _ = Real.exp (-(κ₁ - kappa c) * x) := by
        rw [← Real.exp_neg, mul_one]
        congr 1
        ring
  calc
    |U x - Real.exp (-(kappa c) * x)| = e * |r| := by
      have hsub : U x - e = e * r := by
        dsimp [r]
        field_simp [ne_of_gt he_pos]
      rw [show Real.exp (-(kappa c) * x) = e by
        dsimp [e]
        congr 1
        ring, hsub, abs_mul,
        abs_of_nonneg he_pos.le]
    _ ≤ e * Real.exp (-(κ₁ - kappa c) * x) :=
      mul_le_mul_of_nonneg_left hr he_pos.le
    _ = Real.exp (-κ₁ * x) := by
      dsimp [e]
      rw [← Real.exp_add]
      congr 1
      ring
/-- Two profiles with the same right-tail asymptotic rate differ by twice
the eventual tail-error envelope. -/
theorem HasWaveRightTailAsymptotic.eventually_abs_sub_abs_le_two_exp
    {c κ₁ : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h₁ : HasWaveRightTailAsymptotic c κ₁ U₁)
    (h₂ : HasWaveRightTailAsymptotic c κ₁ U₂) :
    ∀ᶠ x in atTop,
      |U₂ x - U₁ x| ≤ 2 * Real.exp (-κ₁ * x) := by
  filter_upwards [h₁.eventually_abs_sub_exp_le,
    h₂.eventually_abs_sub_exp_le] with x hx₁ hx₂
  let E : ℝ := Real.exp (-(kappa c) * x)
  have htri :
      |U₂ x - U₁ x| ≤ |U₂ x - E| + |U₁ x - E| := by
    have h :=
      abs_sub_le (U₂ x - E) 0 (U₁ x - E)
    have hsub : (U₂ x - E) - (U₁ x - E) = U₂ x - U₁ x := by ring
    simpa [hsub, abs_neg, abs_sub_comm] using h
  calc
    |U₂ x - U₁ x| ≤ |U₂ x - E| + |U₁ x - E| := htri
    _ ≤ Real.exp (-κ₁ * x) + Real.exp (-κ₁ * x) :=
      add_le_add (by simpa [E] using hx₂) (by simpa [E] using hx₁)
    _ = 2 * Real.exp (-κ₁ * x) := by ring
/-- Common right-tail asymptotics at rate `κ₁` imply the weighted initial
closeness needed to use wave `U₂` as nearby Cauchy data for stability around
`U₁`, as long as the stability weight lies below `κ₁`. -/
theorem WeightedL2InitialCloseness.of_common_waveRightTailAsymptotic
    {p : CMParams} {c η κ₁ : ℝ} {U₁ U₂ : ℝ → ℝ}
    (hη : 0 < η) (hηκ₁ : η < κ₁)
    (hU₁_cont : Continuous U₁) (hU₂_cont : Continuous U₂)
    (hbound₁ : HasWaveUpperTailBound p c U₁)
    (hbound₂ : HasWaveUpperTailBound p c U₂)
    (htail₁ : HasWaveRightTailAsymptotic c κ₁ U₁)
    (htail₂ : HasWaveRightTailAsymptotic c κ₁ U₂) :
    WeightedL2InitialCloseness η U₂ U₁ := by
  refine
    WeightedL2InitialCloseness.of_left_exp_bound_eventual_right_exp_bound
      (η := η) (δ := 2 * (κ₁ - η)) hη (by linarith) ?_ ?_ ?_
  · exact
      (Continuous.mul
        (Real.continuous_exp.comp
          ((continuous_const.mul continuous_const).mul continuous_id))
        ((hU₂_cont.sub hU₁_cont).abs.pow 2)).aestronglyMeasurable
  · have hM_pos : 0 < MChi p :=
      lt_of_lt_of_le (hbound₁.pos 0) (hbound₁.le_MChi 0)
    refine ⟨(2 * MChi p) ^ 2, sq_nonneg _, fun x => ?_⟩
    exact
      weightedL2_integrand_norm_le_of_abs_sub_le
        (η := η) (A := 2 * MChi p)
        (u₀ := U₂) (U := U₁) (by linarith)
        (hbound₁.abs_sub_le_two_MChi hbound₂ x)
  · have hevent :
        ∀ᶠ x in atTop, |U₂ x - U₁ x| ≤ 2 * Real.exp (-κ₁ * x) :=
      htail₁.eventually_abs_sub_abs_le_two_exp htail₂
    rcases eventually_atTop.1 hevent with ⟨R, hR⟩
    refine ⟨R, 4, by norm_num, fun x hx => ?_⟩
    have habs : |U₂ x - U₁ x| ≤ 2 * Real.exp (-κ₁ * x) :=
      hR x (le_of_lt hx)
    have hraw :=
      weightedL2_integrand_norm_le_of_abs_sub_le_exp
        (η := η) (β := κ₁) (B := 2)
        (u₀ := U₂) (U := U₁) (by norm_num : (0 : ℝ) ≤ 2) habs
    convert hraw using 2
    ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem weightRootMinus_pos
    {c A B : ℝ} (hB : 0 ≤ B)
    (hspeed : A + 2 * Real.sqrt (1 + B) < c) :
    0 < weightRootMinus c A B := by
  have hbase : 0 < 1 + B := by linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (1 + B) := Real.sqrt_nonneg _
  have hcA : 0 < c - A := by linarith
  have hsqrt_lt :
      Real.sqrt (weightDiscriminant c A B) < c - A := by
    rw [Real.sqrt_lt' hcA]
    unfold weightDiscriminant
    nlinarith
  unfold weightRootMinus
  linarith
theorem weightQuadratic_neg_between_roots
    {c A B η : ℝ}
    (hdisc : 0 < weightDiscriminant c A B)
    (hminus : weightRootMinus c A B < η)
    (hplus : η < weightRootPlus c A B) :
    weightQuadratic c A B η < 0 := by
  rw [weightQuadratic_factor hdisc.le]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hminus) (sub_neg.mpr hplus)
theorem weightQuadratic_at_unperturbed_root
    {c A B k : ℝ} (hk : k ^ 2 - c * k + 1 = 0) :
    weightQuadratic c A B k = A * k + B := by
  unfold weightQuadratic
  nlinarith
theorem weightQuadratic_at_kappa
    {c A B : ℝ} (hc : 2 ≤ c) :
    weightQuadratic c A B (kappa c) = A * kappa c + B :=
  weightQuadratic_at_unperturbed_root (kappa_quadratic_eq_zero hc)
/-- The weak comparison, including the unperturbed case `A = B = 0`.
Unlike the strict comparison above, this needs no separate strict-correction
hypothesis. -/
theorem weight_kappa_le_rootMinus
    {c A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hspeed : A + 2 * Real.sqrt (1 + B) < c) :
    kappa c ≤ weightRootMinus c A B := by
  have hdisc : 0 < weightDiscriminant c A B :=
    weightDiscriminant_pos_of_speed hB hspeed
  have hbase : 1 ≤ 1 + B := by linarith
  have hsqrt_one : 1 ≤ Real.sqrt (1 + B) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt (1 + B) := Real.sqrt_le_sqrt hbase
  have hcA : 2 < c - A := by linarith
  have hc : 2 < c := by linarith
  have hk_one : kappa c < 1 := kappa_lt_one_of_two_lt hc
  have hrootPlus_mid : (c - A) / 2 < weightRootPlus c A B := by
    have hsqrt_disc : 0 < Real.sqrt (weightDiscriminant c A B) :=
      Real.sqrt_pos.2 hdisc
    unfold weightRootPlus
    linarith
  have hk_plus : kappa c < weightRootPlus c A B := by
    have hmid : 1 < (c - A) / 2 := by linarith
    linarith
  have hk_nonneg : 0 ≤ kappa c := kappa_nonneg_of_two_le hc.le
  have hq_nonneg : 0 ≤ weightQuadratic c A B (kappa c) := by
    rw [weightQuadratic_at_kappa hc.le]
    positivity
  by_contra hnot
  have hminus : weightRootMinus c A B < kappa c := lt_of_not_ge hnot
  have hq_neg : weightQuadratic c A B (kappa c) < 0 :=
    weightQuadratic_neg_between_roots hdisc hminus hk_plus
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
namespace WaveStabilityBudget
theorem speed_at
    {p : CMParams} {cStarStar : ℝ → ℝ}
    (h : WaveStabilityBudget p cStarStar)
    {c : ℝ} (hc : cStarStar p.χ < c) :
    h.A + 2 * Real.sqrt (1 + h.B) < c :=
  lt_of_le_of_lt h.speed_le hc
theorem discriminant_pos
    {p : CMParams} {cStarStar : ℝ → ℝ}
    (h : WaveStabilityBudget p cStarStar)
    {c : ℝ} (hc : cStarStar p.χ < c) :
    0 < weightDiscriminant c h.A h.B :=
  weightDiscriminant_pos_of_speed h.B_nonneg (h.speed_at hc)
theorem rootMinus_pos
    {p : CMParams} {cStarStar : ℝ → ℝ}
    (h : WaveStabilityBudget p cStarStar)
    {c : ℝ} (hc : cStarStar p.χ < c) :
    0 < weightRootMinus c h.A h.B :=
  weightRootMinus_pos h.B_nonneg (h.speed_at hc)
theorem kappa_le_rootMinus
    {p : CMParams} {cStarStar : ℝ → ℝ}
    (h : WaveStabilityBudget p cStarStar)
    {c : ℝ} (hc : cStarStar p.χ < c) :
    kappa c ≤ weightRootMinus c h.A h.B :=
  weight_kappa_le_rootMinus h.A_nonneg h.B_nonneg (h.speed_at hc)
theorem quadratic_neg
    {p : CMParams} {cStarStar : ℝ → ℝ}
    (h : WaveStabilityBudget p cStarStar)
    {c η : ℝ} (hc : cStarStar p.χ < c)
    (hminus : weightRootMinus c h.A h.B < η)
    (hcap : η < stabilityWeightCap p) :
    weightQuadratic c h.A h.B η < 0 :=
  weightQuadratic_neg_between_roots (h.discriminant_pos hc) hminus
    (hcap.trans (h.cap_between c hc).2)
end WaveStabilityBudget
end Chemotaxis.Paper1
end
end

section
open Filter Topology Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Any fixed coefficient times the missing right-kernel mass can be made
smaller than a prescribed positive reaction budget by taking a sufficiently
wide buffer. -/
theorem exists_nonneg_buffer_exp_defect_lt
    {K budget : ℝ} (hbudget : 0 < budget) :
    ∃ R : ℝ, 0 ≤ R ∧ K * (Real.exp (-R) / 2) < budget := by
  have hneg : Tendsto (fun R : ℝ => -R) atTop atBot :=
    tendsto_neg_atTop_atBot
  have hexp : Tendsto (fun R : ℝ => Real.exp (-R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hscaled : Tendsto
      (fun R : ℝ => (K / 2) * Real.exp (-R)) atTop (𝓝 0) := by
    simpa using hexp.const_mul (K / 2)
  have hsmall : ∀ᶠ R : ℝ in atTop,
      (K / 2) * Real.exp (-R) < budget :=
    hscaled (Iio_mem_nhds hbudget)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hsmall
  let R : ℝ := max R₀ 0
  refine ⟨R, le_max_right _ _, ?_⟩
  have hraw := hR₀ R (le_max_left _ _)
  calc
    K * (Real.exp (-R) / 2) = (K / 2) * Real.exp (-R) := by ring
    _ < budget := hraw
end Chemotaxis.Paper1
end
end

section
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem uniformMovingFrameLeftTailConvergence_of_leftEquilibrium
    {c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu : UniformCoMovingLeftEquilibriumConvergence c u)
    (hU : Tendsto U atBot (𝓝 1)) :
    UniformMovingFrameLeftTailConvergence 0 (coMovingPath c u) U := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  rcases hu (ε / 2) hε2 with ⟨Ru, T, hu⟩
  have hUev : ∀ᶠ z in atBot, |U z - 1| < ε / 2 := by
    have hball : Metric.ball (1 : ℝ) (ε / 2) ∈ 𝓝 (1 : ℝ) :=
      Metric.ball_mem_nhds _ hε2
    have hev := hU hball
    filter_upwards [hev] with z hz
    simpa [Metric.mem_ball, Real.dist_eq] using hz
  rcases eventually_atBot.1 hUev with ⟨A, hA⟩
  refine ⟨max Ru (-A), T, ?_⟩
  intro t z ht hz
  have hz0 : z ≤ -max Ru (-A) := by simpa using hz
  have hzRu : z ≤ -Ru := by
    exact hz0.trans (neg_le_neg (le_max_left Ru (-A)))
  have hcut : -(max Ru (-A)) ≤ A := by
    have h := neg_le_neg (le_max_right Ru (-A))
    simpa using h
  have hzA : z ≤ A := hz0.trans hcut
  have hu' := hu t z ht hzRu
  have hU' := hA z hzA
  have htriangle :
      |coMovingPath c u t z - U z| ≤
        |coMovingPath c u t z - 1| + |U z - 1| := by
    calc
      |coMovingPath c u t z - U z| =
          |(coMovingPath c u t z - 1) + (1 - U z)| := by
            congr 1
            ring
      _ ≤ |coMovingPath c u t z - 1| + |1 - U z| :=
        abs_add_le _ _
      _ = |coMovingPath c u t z - 1| + |U z - 1| := by
        rw [abs_sub_comm 1 (U z)]
  have hfinal : |coMovingPath c u t z - U z| < ε := by
    calc
      |coMovingPath c u t z - U z| ≤
          |coMovingPath c u t z - 1| + |U z - 1| := htriangle
      _ < ε / 2 + ε / 2 := add_lt_add hu' hU'
      _ = ε := by ring
  simpa [movingFrameError] using hfinal
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
 lemma interval_constant_integral_compact
    {a b C : ℝ} (hab : a ≤ b) :
    ∫ _x : ℝ in Set.Icc a b, C = C * (b - a) := by
  simp [hab, mul_comm]
/-- Weighted convergence and the eventual spatial modulus imply uniform
late-time convergence on every prescribed closed co-moving interval. -/
theorem eventually_coMovingPath_close_on_Icc_of_weightedL2_of_spatialModulus
    {eta c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (heta : 0 < eta)
    (hweighted : CoMovingWeightedL2Convergence eta c u U)
    (hmod : EventuallyUniformMovingFrameSpatialModulus 0
      (coMovingPath c u) U)
    {a b : ℝ} :
    ∀ epsilon > 0, ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      ∀ z ∈ Set.Icc a b, |coMovingPath c u t z - U z| < epsilon := by
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, Tmod, hmod_event⟩ :=
    hmod (epsilon / 2) (by positivity)
  let r : ℝ := delta / 2
  let C : ℝ := Real.exp (2 * eta * (a - r)) * (epsilon / 2) ^ 2
  let K : ℝ := C * (2 * r)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hrdelta : r < delta := by
    dsimp [r]
    linarith
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hsmall : ∀ᶠ t in atTop,
      coMovingWeightedL2Energy eta c u U t < K :=
    hweighted.2 (Iio_mem_nhds hK)
  obtain ⟨Tenergy, henergy⟩ :=
    eventually_atTop.1 (hweighted.1.and hsmall)
  refine ⟨max Tmod Tenergy, ?_⟩
  intro t ht z hz
  have htmod : Tmod ≤ t := (le_max_left _ _).trans ht
  have htenergy : Tenergy ≤ t := (le_max_right _ _).trans ht
  obtain ⟨hint, hsmall_t⟩ := henergy t htenergy
  by_contra hnot
  have hze : epsilon ≤ |coMovingPath c u t z - U z| :=
    le_of_not_gt hnot
  have hpointwise : ∀ y ∈ Set.Icc (z - r) (z + r),
      C ≤ Real.exp (2 * eta * y) *
        |coMovingPath c u t y - U y| ^ 2 := by
    intro y hy
    have hzy : |z - y| ≤ r := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have hnear := hmod_event t z y htmod (hzy.trans_lt hrdelta)
    have hnear' :
        |(coMovingPath c u t z - U z) -
            (coMovingPath c u t y - U y)| < epsilon / 2 := by
      simpa [movingFrameError] using hnear
    have htriangle :
        |coMovingPath c u t z - U z| ≤
          |(coMovingPath c u t z - U z) -
              (coMovingPath c u t y - U y)| +
            |coMovingPath c u t y - U y| := by
      calc
        |coMovingPath c u t z - U z| =
            |((coMovingPath c u t z - U z) -
                (coMovingPath c u t y - U y)) +
              (coMovingPath c u t y - U y)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hey : epsilon / 2 < |coMovingPath c u t y - U y| := by
      linarith
    have hybase : a - r ≤ y := by
      linarith [hz.1, hy.1]
    have hweight :
        Real.exp (2 * eta * (a - r)) ≤ Real.exp (2 * eta * y) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hybase (by positivity)
    have hsquare :
        (epsilon / 2) ^ 2 ≤ |coMovingPath c u t y - U y| ^ 2 := by
      nlinarith [abs_nonneg (coMovingPath c u t y - U y)]
    dsimp [C]
    exact mul_le_mul hweight hsquare (sq_nonneg _) (Real.exp_pos _).le
  have hconst_int :
      IntegrableOn (fun _y : ℝ => C) (Set.Icc (z - r) (z + r)) := by
    exact integrableOn_const (by simp [Real.volume_Icc])
  have hrestricted_int : IntegrableOn
      (fun y : ℝ => Real.exp (2 * eta * y) *
        |coMovingPath c u t y - U y| ^ 2)
      (Set.Icc (z - r) (z + r)) := hint.integrableOn
  have hlower_restricted :
      (∫ _y : ℝ in Set.Icc (z - r) (z + r), C) ≤
        ∫ y : ℝ in Set.Icc (z - r) (z + r),
          Real.exp (2 * eta * y) *
            |coMovingPath c u t y - U y| ^ 2 :=
    MeasureTheory.setIntegral_mono_on hconst_int hrestricted_int
      measurableSet_Icc hpointwise
  have hrestricted_global :
      (∫ y : ℝ in Set.Icc (z - r) (z + r),
          Real.exp (2 * eta * y) *
            |coMovingPath c u t y - U y| ^ 2) ≤
        coMovingWeightedL2Energy eta c u U t := by
    exact MeasureTheory.setIntegral_le_integral hint
      (Eventually.of_forall fun y =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hinterval :
      (∫ _y : ℝ in Set.Icc (z - r) (z + r), C) = K := by
    rw [interval_constant_integral_compact]
    · dsimp [K]
      ring
    · linarith
  rw [hinterval] at hlower_restricted
  exact (not_lt_of_ge (hlower_restricted.trans hrestricted_global)) hsmall_t
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem two_le_gamma_add_inv (p : CMParams) :
    2 ≤ p.γ + p.γ⁻¹ := by
  have hγpos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
  have hγne : p.γ ≠ 0 := ne_of_gt hγpos
  have hid : p.γ + p.γ⁻¹ - 2 = (p.γ - 1) ^ 2 / p.γ := by
    field_simp [hγne]
    ring
  have hnonneg : 0 ≤ p.γ + p.γ⁻¹ - 2 := by
    rw [hid]
    exact div_nonneg (sq_nonneg _) hγpos.le
  linarith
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
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem frozenElliptic_deriv_comp_add_const
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x) (a x : ℝ) :
    deriv (frozenElliptic p (fun y => U (y + a))) x =
      deriv (frozenElliptic p U) (x + a) := by
  rw [frozenElliptic_comp_add_const_fun p hU hU0 a]
  exact deriv_comp_add_const (frozenElliptic p U) a x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem StableWaveParameterRegime.toWholeLineCauchyCeilingRegime
    {p : CMParams} (h : StableWaveParameterRegime p) :
    WholeLineCauchyCeilingRegime p := by
  rcases h with hneg | hpos
  · exact Or.inl hneg.1.le
  · exact Or.inr ⟨hpos.1, Or.inr ⟨lt_of_lt_of_le hpos.2.1 (chiStar_le_one p),
      hpos.2.2⟩⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
theorem CoMovingWeightedL2Convergence.of_eventual_bound_tendsto_zero
    {η c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ} {B : ℝ → ℝ}
    (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ᶠ t in atTop, coMovingWeightedL2Energy η c u U t ≤ B t)
    (henergy_int : ∀ᶠ t in atTop, Integrable (fun z : ℝ =>
      Real.exp (2 * η * z) * |u t (z + c * t) - U z| ^ 2)) :
    CoMovingWeightedL2Convergence η c u U := by
  unfold CoMovingWeightedL2Convergence
  refine ⟨henergy_int, ?_⟩
  have hnonneg : ∀ᶠ t in atTop, 0 ≤ coMovingWeightedL2Energy η c u U t :=
    Eventually.of_forall fun t => integral_nonneg fun z =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact squeeze_zero' hnonneg hbound hB
theorem CoMovingWeightedL2Convergence.of_eventual_exponential_decay
    {η c lam A : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hlam : 0 < lam)
    (hdecay : ∀ᶠ t in atTop,
      coMovingWeightedL2Energy η c u U t ≤ A * Real.exp (-lam * t))
    (henergy_int : ∀ᶠ t in atTop, Integrable (fun z : ℝ =>
      Real.exp (2 * η * z) * |u t (z + c * t) - U z| ^ 2)) :
    CoMovingWeightedL2Convergence η c u U := by
  have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop := by
    simpa [mul_comm] using Filter.tendsto_id.atTop_mul_const hlam
  have hneg : Tendsto (fun t : ℝ => -(lam * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(lam * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hupper : Tendsto (fun t : ℝ => A * Real.exp (-lam * t)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hexp
  exact CoMovingWeightedL2Convergence.of_eventual_bound_tendsto_zero
    hupper hdecay henergy_int
/-- The proved interval-localization upgrade applied in the stationary wave
coordinate.  All three extra hypotheses are genuine Step 4 inputs; weighted
`L²` decay alone is not enough at the left end. -/
theorem uniformMovingFrameConvergence_of_coMovingWeightedL2_of_modulus_of_leftTail
    {η c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hη : 0 < η)
    (henergy_int :
      EventuallyIntegrableMovingFrameEnergy η 0 (coMovingPath c u) U)
    (hweighted : CoMovingWeightedL2Convergence η c u U)
    (hmod :
      EventuallyUniformMovingFrameSpatialModulus 0 (coMovingPath c u) U)
    (hleft : UniformMovingFrameLeftTailConvergence 0 (coMovingPath c u) U) :
    UniformMovingFrameConvergence c u U := by
  have hweighted_zero :
      WeightedL2MovingFrameConvergence η 0 (coMovingPath c u) U := by
    unfold CoMovingWeightedL2Convergence coMovingWeightedL2Energy at hweighted
    unfold WeightedL2MovingFrameConvergence
    simpa [coMovingPath] using hweighted.2
  have huniform_zero :
      UniformMovingFrameConvergence 0 (coMovingPath c u) U :=
    uniformMovingFrameConvergence_of_weightedL2_of_spatialModulus_of_leftTail
      hη (le_refl 0) henergy_int hweighted_zero hmod hleft
  intro ε hε
  rcases huniform_zero ε hε with ⟨T, hT⟩
  refine ⟨T, fun t x ht => ?_⟩
  have hz := hT t (x - c * t) ht
  simpa [coMovingPath] using hz
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
theorem correctedCStarStar_baseline_le (p : CMParams) :
    stabilitySpeedBaseline p ≤ correctedCStarStar p p.χ := by
  rw [correctedCStarStar_value]
  exact (stabilitySpeedBaseline_le_cStarStarWitness p).trans
    (le_max_left _ _)
theorem correctedCStarStar_asymptotic_of_chi_ne_zero
    (p : CMParams) (hχ : p.χ ≠ 0) :
    StabilitySpeedThresholdFamilyAsymptotic p
      (correctedCStarStar p) := by
  refine ⟨1, one_pos, |p.χ|, abs_pos.mpr hχ, ?_⟩
  intro χ hχsmall
  have hne : χ ≠ p.χ := by
    intro heq
    subst χ
    exact (lt_irrefl |p.χ|) hχsmall
  rw [correctedCStarStar]
  simp only [hne, ↓reduceIte, cStarStarWitness]
  have hpow : 0 ≤ |χ| ^ (1 / 6 : ℝ) :=
    Real.rpow_nonneg (abs_nonneg χ) _
  rw [show p.γ + p.γ⁻¹ + |χ| ^ (1 / 6 : ℝ) -
      (p.γ + p.γ⁻¹) = |χ| ^ (1 / 6 : ℝ) by ring,
    abs_of_nonneg hpow, one_mul]
theorem concreteRequiredSpeed_eq_witness_of_chi_eq_zero
    (p : CMParams) (hχ : p.χ = 0) :
    concreteRequiredSpeed p = cStarStarWitness p 0 := by
  have hγpos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
  have hγinv : 0 < p.γ⁻¹ := inv_pos.mpr hγpos
  have hγtwo : 2 ≤ p.γ + p.γ⁻¹ := two_le_gamma_add_inv p
  have hM : MChi p = 1 := by simp [MChi, hχ]
  have hA : weightConcreteA p = 0 := by
    simp [weightConcreteA, weightCorrectedAFromBounds,
      concreteB1, concreteB3, hχ]
  have hB : weightConcreteB p = 0 := by
    simp [weightConcreteB, weightCorrectedBFromBounds, hχ]
  have hremark : remarkSpeedThreshold p = p.γ + p.γ⁻¹ := by
    have hsigma : remark5ChiSigma p waveSigma = 0 := by
      rw [remark5ChiSigma, hχ, abs_zero,
        Real.zero_rpow (by norm_num [waveSigma] : waveSigma ≠ 0)]
    simp only [remarkSpeedThreshold, hsigma, add_zero, hχ, abs_zero,
      mul_zero, zero_mul, one_div]
    exact max_eq_left (by positivity)
  have hbarrier : waveMonotoneBarrierSpeed p = 2 := by
    norm_num [waveMonotoneBarrierSpeed, waveRiccatiB, hM, hχ]
  have hcap : weightConcreteCapThreshold p = 2 := by
    norm_num [weightConcreteCapThreshold, hA, hB, stabilityWeightCap,
      waveSigma, hχ]
  simp [concreteRequiredSpeed, cStarStarWitness, hremark,
    hbarrier, hcap, hχ, max_eq_left hγtwo]
theorem correctedCStarStar_asymptotic_of_chi_eq_zero
    (p : CMParams) (hχ : p.χ = 0) :
    StabilitySpeedThresholdFamilyAsymptotic p
      (correctedCStarStar p) := by
  have hrequired := concreteRequiredSpeed_eq_witness_of_chi_eq_zero p hχ
  have heq : correctedCStarStar p = cStarStarWitness p := by
    funext χ
    by_cases hχ0 : χ = p.χ
    · subst χ
      simp [correctedCStarStar, hrequired, hχ]
    · simp [correctedCStarStar, hχ0]
  rw [heq]
  exact cStarStarWitness_asymptotic p
theorem correctedCStarStar_asymptotic (p : CMParams) :
    StabilitySpeedThresholdFamilyAsymptotic p
      (correctedCStarStar p) := by
  by_cases hχ : p.χ = 0
  · exact correctedCStarStar_asymptotic_of_chi_eq_zero p hχ
  · exact correctedCStarStar_asymptotic_of_chi_ne_zero p hχ
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The corrected scalar energy coefficient is continuous in a positive
common profile bound.  Positivity is needed because some real powers have
negative exponents. -/
theorem weightCommonQuadratic_continuousAt
    (p : CMParams) {M : ℝ} (hM : 0 < M) (c η : ℝ) :
    ContinuousAt
      (fun R => weightQuadratic c
        (weightCommonA p R) (weightCommonB p R) η) M := by
  unfold weightQuadratic weightCommonA weightCommonB
    commonB1 commonB2 commonB3 commonB4
    commonResolverK fluxB1Cap
    fluxB2BoundFromDerivativeData
    weightCorrectedAFromBounds weightCorrectedBFromBounds
    correctedResolverCapFactor
  have hMne : M ≠ 0 := ne_of_gt hM
  have hpow_mg : ContinuousAt (fun R : ℝ => R ^ (p.m + p.γ - 1)) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_m1 : ContinuousAt (fun R : ℝ => R ^ (p.m - 1)) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_2g1 : ContinuousAt (fun R : ℝ => R ^ (2 * (p.γ - 1))) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_g : ContinuousAt (fun R : ℝ => R ^ p.γ) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_m2 : ContinuousAt (fun R : ℝ => R ^ (p.m - 2)) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_m : ContinuousAt (fun R : ℝ => R ^ p.m) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  fun_prop
/-- Strict negativity of the corrected scalar coefficient persists at some
strictly larger positive common bound. -/
theorem exists_common_bound_gt_of_quadratic_neg
    (p : CMParams) {M0 c η : ℝ} (hM0 : 0 < M0)
    (hneg : weightQuadratic c
      (weightCommonA p M0) (weightCommonB p M0) η < 0) :
    ∃ M : ℝ, M0 < M ∧
      weightQuadratic c
        (weightCommonA p M) (weightCommonB p M) η < 0 := by
  let f : ℝ → ℝ := fun M => weightQuadratic c
    (weightCommonA p M) (weightCommonB p M) η
  have hcont : ContinuousAt f M0 := by
    exact weightCommonQuadratic_continuousAt p hM0 c η
  have hbase : f M0 < 0 := by
    simpa [f] using hneg
  have hpre : f ⁻¹' Set.Iio 0 ∈ 𝓝 M0 :=
    hcont (Iio_mem_nhds hbase)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ, hball⟩
  refine ⟨M0 + δ / 2, by linarith, ?_⟩
  have hmem : M0 + δ / 2 ∈ Metric.ball M0 δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact hball hmem
/-- Specialization of the continuity choice at the paper's asymptotic
ceiling `MChi`. -/
theorem exists_common_bound_gt_MChi_of_quadratic_neg
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    {c η : ℝ}
    (hneg : weightQuadratic c
      (weightConcreteA p) (weightConcreteB p) η < 0) :
    ∃ M : ℝ, MChi p < M ∧
      weightQuadratic c
        (weightCommonA p M) (weightCommonB p M) η < 0 := by
  apply exists_common_bound_gt_of_quadratic_neg p hregime.MChi_pos
  have hsimpa := hneg
  simp only [gt_iff_lt] at hsimpa ⊢; exact hsimpa
/-- Every admissible corrected root-window weight admits a strictly larger
common bound while retaining the negative energy coefficient. -/
theorem exists_common_bound_gt_MChi_of_weight_window
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    {c η : ℝ} (hc : correctedCStarStar p p.χ < c)
    (hminus : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < η)
    (hcap : η < stabilityWeightCap p) :
    ∃ M : ℝ, MChi p < M ∧
      weightQuadratic c
        (weightCommonA p M) (weightCommonB p M) η < 0 := by
  apply exists_common_bound_gt_MChi_of_quadratic_neg p hregime
  simpa using (weightConcreteStabilityBudget p hregime).quadratic_neg
    hc hminus hcap
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedEnergy_eq_coMovingWeightedL2Energy
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t : ℝ) :
    weightedEnergy η c u U t =
      coMovingWeightedL2Energy η c u U t := by
  unfold weightedEnergy weightedHalfEnergy
    Chemotaxis.Paper1.wholeLineHalfEnergy coMovingWeightedL2Energy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold weightedPopulation coMovingPath
  rw [sq_abs, mul_pow]
  have hexp : Real.exp (η * x) ^ 2 = Real.exp (2 * η * x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- An eventually dissipative scalar energy decays exponentially from some
strictly positive tail time.  The continuity and derivative hypotheses are
needed only on the open positive-time half-line. -/
theorem scalarEnergy_eventual_exponential_bound_of_eventual_positive_time_deriv
    {E : ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn E (Set.Ioi (0 : ℝ)))
    (hderiv : ∀ t : ℝ, 0 < t → HasDerivAt E (deriv E t) t)
    (hgrowth : ∀ᶠ t in atTop, deriv E t ≤ C * E t) :
    ∃ a : ℝ, 0 < a ∧
      ∀ t : ℝ, a ≤ t → E t ≤ E a * Real.exp (C * (t - a)) := by
  rcases eventually_atTop.1 hgrowth with ⟨T, hT⟩
  let a : ℝ := max 1 T
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left 1 T)
  have hTa : T ≤ a := le_max_right 1 T
  refine ⟨a, ha_pos, ?_⟩
  intro t hat
  have hcont_at : ContinuousOn E (Set.Icc a t) := by
    apply hcont.mono
    intro s hs
    exact lt_of_lt_of_le ha_pos hs.1
  have hderiv_at : ∀ s ∈ Set.Ico a t,
      HasDerivWithinAt E (deriv E s) (Set.Ici s) s := by
    intro s hs
    exact (hderiv s (lt_of_lt_of_le ha_pos hs.1)).hasDerivWithinAt
  have hgrowth_at : ∀ s ∈ Set.Ico a t,
      deriv E s ≤ C * E s + 0 := by
    intro s hs
    simpa using hT s (hTa.trans hs.1)
  have hgronwall := le_gronwallBound_of_liminf_deriv_right_le
    (f := E) (f' := fun s => deriv E s)
    (δ := E a) (K := C) (ε := 0) (a := a) (b := t)
    hcont_at
    (fun s hs r hr => (hderiv_at s hs).liminf_right_slope_le hr)
    (le_refl _) hgrowth_at t ⟨hat, le_rfl⟩
  simpa only [gronwallBound_ε0] using hgronwall
/-- The canonical weighted energy converges to zero when its positive-time
derivative is eventually bounded by a strictly negative multiple of itself.
Eventual integrability is retained explicitly to exclude the convention that
the integral of a non-integrable function is zero. -/
theorem CoMovingWeightedL2Convergence.of_weightedEnergy_eventual_decay
    {eta c C : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hC : C < 0)
    (hcont : ContinuousOn
      (weightedEnergy eta c u U) (Set.Ioi (0 : ℝ)))
    (hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt (weightedEnergy eta c u U)
        (deriv (weightedEnergy eta c u U) t) t)
    (hgrowth : ∀ᶠ t in atTop,
      deriv (weightedEnergy eta c u U) t ≤
        C * weightedEnergy eta c u U t)
    (henergy_int : ∀ᶠ t in atTop, Integrable (fun z : ℝ =>
      Real.exp (2 * eta * z) * |u t (z + c * t) - U z| ^ 2)) :
    CoMovingWeightedL2Convergence eta c u U := by
  rcases
      scalarEnergy_eventual_exponential_bound_of_eventual_positive_time_deriv
        hcont hderiv hgrowth with
    ⟨a, _ha, hdecay_tail⟩
  let lam : ℝ := -C
  let A : ℝ := weightedEnergy eta c u U a * Real.exp (-C * a)
  have hlam : 0 < lam := by
    dsimp [lam]
    linarith
  have hdecay : ∀ᶠ t in atTop,
      coMovingWeightedL2Energy eta c u U t ≤
        A * Real.exp (-lam * t) := by
    filter_upwards [eventually_ge_atTop a] with t hat
    rw [← weightedEnergy_eq_coMovingWeightedL2Energy]
    calc
      weightedEnergy eta c u U t ≤
          weightedEnergy eta c u U a * Real.exp (C * (t - a)) :=
        hdecay_tail t hat
      _ = A * Real.exp (-lam * t) := by
        dsimp [A, lam]
        have hsign : - -C * t = C * t := by ring
        rw [hsign, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  exact CoMovingWeightedL2Convergence.of_eventual_exponential_decay
    hlam hdecay henergy_int
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Norm continuity of a BUC trajectory gives the uniform initial trace
required by the Paper 1 Cauchy-solution interface. -/
theorem wholeLineBUCTrajectoryExtend_hasUniformInitialTrace
    {T : ℝ} (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (u₀ : WholeLineBUC)
    (hinit : U ⟨0, le_rfl, hT⟩ = u₀) :
    HasUniformInitialTrace
      (fun t x => (wholeLineBUCTrajectoryExtend hT U t).1 x) u₀.1 := by
  intro ε hε
  have hcont : ContinuousAt (wholeLineBUCTrajectoryExtend hT U) 0 :=
    (wholeLineBUCTrajectoryExtend_continuous hT U).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont ε hε with ⟨δ, hδ, hclose⟩
  refine ⟨δ, hδ, ?_⟩
  intro t x ht htδ
  have hdist : dist t 0 < δ := by
    simpa [Real.dist_eq, abs_of_nonneg ht] using htδ
  have hclose' := hclose hdist
  have hext0 : wholeLineBUCTrajectoryExtend hT U 0 = U ⟨0, le_rfl, hT⟩ :=
    wholeLineBUCTrajectoryExtend_eq hT U ⟨le_rfl, hT⟩
  rw [hext0, hinit] at hclose'
  exact (WholeLineBUC.pointwise_abs_sub_le_dist
    (wholeLineBUCTrajectoryExtend hT U t) u₀ x).trans_lt hclose'
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyGlobalBUC_zero
    (p : CMParams) (u₀ : WholeLineBUC) :
    wholeLineCauchyGlobalBUC p u₀ 0 = u₀ := by
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ)
      (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨le_rfl, (wholeLineCauchyGlobalSegmentTime_pos p u₀).le⟩
  have heq := wholeLineCauchyGlobalBUC_eq_segment p u₀ (t := 0) le_rfl
  have heq' : wholeLineCauchyGlobalBUC p u₀ 0 =
      wholeLineCauchyGlobalSegment p u₀ 0 ⟨0, hzero⟩ := by
    simpa [wholeLineCauchyGlobalIndex, wholeLineCauchyGlobalLocalTime] using heq
  have hinit : wholeLineCauchyGlobalSegment p u₀ 0 ⟨0, hzero⟩ = u₀ := by
    simpa [wholeLineCauchyGlobalSegment, wholeLineCauchyGlobalDatum] using
      (wholeLineCauchyBUCMildFixedPoint_initial
        p (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le u₀
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) hzero)
  exact heq'.trans hinit
theorem wholeLineCauchyGlobal_hasInitialDatum
    (p : CMParams) (u₀ : WholeLineBUC) :
    HasInitialDatum (wholeLineCauchyGlobalU p u₀) u₀.1 := by
  intro x
  exact congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_zero p u₀)
theorem wholeLineCauchyGlobal_hasUniformInitialTrace
    (p : CMParams) (u₀ : WholeLineBUC) :
    HasUniformInitialTrace (wholeLineCauchyGlobalU p u₀) u₀.1 := by
  let U := wholeLineCauchyGlobalSegment p u₀ 0
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ)
      (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨le_rfl, (wholeLineCauchyGlobalSegmentTime_pos p u₀).le⟩
  have hinit : U ⟨0, hzero⟩ = u₀ := by
    simpa [U, wholeLineCauchyGlobalSegment, wholeLineCauchyGlobalDatum] using
      (wholeLineCauchyBUCMildFixedPoint_initial
        p (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le u₀
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) hzero)
  have htrace := wholeLineBUCTrajectoryExtend_hasUniformInitialTrace
    (wholeLineCauchyGlobalSegmentTime_pos p u₀).le U u₀ hinit
  intro ε hε
  rcases htrace ε hε with ⟨d, hd, hclose⟩
  refine ⟨min d (wholeLineCauchyGlobalStep p u₀),
    lt_min hd (wholeLineCauchyGlobalStep_pos p u₀), ?_⟩
  intro t x ht htd
  have htstep : t < wholeLineCauchyGlobalStep p u₀ :=
    htd.trans_le (min_le_right _ _)
  have heq := wholeLineCauchyGlobalBUC_eq_preferred_on_cell
    p u₀ 0 (t := t) (by
      simpa using (show t ∈ Set.Ico
        (((0 : ℕ) : ℝ) * wholeLineCauchyGlobalStep p u₀)
        ((((0 : ℕ) : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀) from
          ⟨by simpa using ht, by simpa using htstep⟩))
  have hpoint := congrArg (fun w : WholeLineBUC => w.1 x) heq
  rw [show wholeLineCauchyGlobalU p u₀ t x =
      (wholeLineBUCTrajectoryExtend
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le U t).1 x by
    simpa [wholeLineCauchyGlobalU, U] using hpoint]
  exact hclose t x ht (htd.trans_le (min_le_left _ _))
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- After the first restart step, the preferred canonical segment is always
evaluated at least one full step away from its initial face. -/
theorem wholeLineCauchyGlobalStep_le_localTime
    (p : CMParams) (u₀ : WholeLineBUC) {t : ℝ}
    (ht : wholeLineCauchyGlobalStep p u₀ ≤ t) :
    wholeLineCauchyGlobalStep p u₀ ≤
      wholeLineCauchyGlobalLocalTime p u₀ t := by
  let δ := wholeLineCauchyGlobalStep p u₀
  have hδ : 0 < δ := wholeLineCauchyGlobalStep_pos p u₀
  have ht0 : 0 ≤ t := hδ.le.trans ht
  have hratio1 : 1 ≤ t / δ := by
    exact (le_div_iff₀ hδ).2 (by simpa [δ] using ht)
  have hratio0 : 0 ≤ t / δ := zero_le_one.trans hratio1
  generalize hk : Nat.floor (t / δ) = k
  cases k with
  | zero =>
      have hlt : t / δ < 1 := by
        simpa [hk] using Nat.lt_floor_add_one (t / δ)
      exact (not_lt_of_ge hratio1 hlt).elim
  | succ n =>
      have hklo : (((n + 1 : ℕ) : ℝ)) ≤ t / δ := by
        have := Nat.floor_le hratio0
        rw [hk] at this
        simpa [Nat.succ_eq_add_one] using this
      have hklo' : (((n + 1 : ℕ) : ℝ)) * δ ≤ t :=
        (le_div_iff₀ hδ).mp hklo
      have hk' :
          Nat.floor (t / wholeLineCauchyGlobalStep p u₀) = n + 1 := by
        simpa [δ] using hk
      unfold wholeLineCauchyGlobalLocalTime wholeLineCauchyGlobalIndex
      rw [if_pos ht0, hk']
      simp only [Nat.pred_succ]
      dsimp [δ] at hklo'
      push_cast at hklo'
      linarith
theorem wholeLineCauchySliceHolderWindowConst_nonneg
    (p : CMParams) {M C a b theta : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 ≤ b)
    (htheta1 : theta < 1) :
    0 ≤ wholeLineCauchySliceHolderWindowConst p M C a b theta := by
  unfold wholeLineCauchySliceHolderWindowConst
  dsimp only
  have hden : 0 < (1 - theta) / 2 := by linarith
  positivity
/-- The explicit slice coefficient is bounded uniformly when the datum norm
and the positive time window have common bounds. -/
theorem wholeLineCauchySliceHolderConst_le_window
    (p : CMParams) {M C a b t theta : ℝ} {u₀ : WholeLineBUC}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hnorm : ‖u₀‖ ≤ C)
    (ha : 0 < a) (ht : t ∈ Set.Icc a b)
    (htheta1 : theta < 1) :
    wholeLineCauchySliceHolderConst p M u₀ t theta ≤
      wholeLineCauchySliceHolderWindowConst p M C a b theta := by
  have ht0 : 0 ≤ t := ha.le.trans ht.1
  have hb0 : 0 ≤ b := ht0.trans ht.2
  have hneg : (-(1 / 2 : ℝ)) ≤ 0 := by norm_num
  have hpowNeg : t ^ (-(1 / 2 : ℝ)) ≤ a ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha ht.1 hneg
  have hexp : 0 < (1 - theta) / 2 := by linarith
  have hpowPos : t ^ ((1 - theta) / 2 : ℝ) ≤
      b ^ ((1 - theta) / 2 : ℝ) :=
    Real.rpow_le_rpow ht0 ht.2 hexp.le
  have hsqrt : Real.sqrt t ≤ Real.sqrt b := Real.sqrt_le_sqrt ht.2
  let A : ℝ := 2 / Real.sqrt (4 * Real.pi)
  let MF : ℝ := M ^ p.m * M ^ p.γ
  let MR : ℝ := M + M * (1 + M ^ p.α)
  let G : ℝ :=
    (2 : ℝ) ^ (1 - theta) *
      ((5 * Real.sqrt 2 / 2) ^ theta *
        (2 / Real.sqrt (4 * Real.pi)) ^ (1 - theta)) * MF
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hMF : 0 ≤ MF := by dsimp [MF]; positivity
  have hMR : 0 ≤ MR := by dsimp [MR]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hheat1 : A * ‖u₀‖ * t ^ (-(1 / 2 : ℝ)) ≤
      A * C * a ^ (-(1 / 2 : ℝ)) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hnorm hA) hpowNeg
      (Real.rpow_nonneg ht0 _) (mul_nonneg hA hC)
  have hheat2 : 2 * ‖u₀‖ ≤ 2 * C := by nlinarith
  have hgrad : G * (t ^ ((1 - theta) / 2 : ℝ) /
        ((1 - theta) / 2)) ≤
      G * (b ^ ((1 - theta) / 2 : ℝ) / ((1 - theta) / 2)) := by
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hpowPos hexp.le) hG
  have hvalue1 : A * MR * (2 * Real.sqrt t) ≤
      A * MR * (2 * Real.sqrt b) := by
    exact mul_le_mul_of_nonneg_left (by nlinarith)
      (mul_nonneg hA hMR)
  have hvalue2 : 2 * (MR * t) ≤ 2 * (MR * b) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht.2 hMR) (by norm_num)
  unfold wholeLineCauchySliceHolderConst
    wholeLineCauchySliceHolderWindowConst
  dsimp only
  exact add_le_add
    (add_le_add (max_le_max hheat1 hheat2)
      (mul_le_mul_of_nonneg_left
        (by simpa [G, MF, mul_assoc] using hgrad) (abs_nonneg p.χ)))
    (max_le_max hvalue1 hvalue2)
/-- Every global canonical slice after the first restart step has one common
spatial `C^(1/2)` coefficient. -/
theorem wholeLineCauchyGlobal_slice_holder_eventual
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t x y : ℝ,
      wholeLineCauchyGlobalStep p u₀ ≤ t →
      |wholeLineCauchyGlobalU p u₀ t x -
          wholeLineCauchyGlobalU p u₀ t y| ≤
        H * |x - y| ^ (1 / 2 : ℝ) := by
  let M := wholeLineCauchyGlobalClamp p u₀
  let C := wholeLineCauchyStableCeiling p u₀
  let a := wholeLineCauchyGlobalStep p u₀
  let b := wholeLineCauchyGlobalSegmentTime p u₀
  let theta : ℝ := 1 / 2
  let H := wholeLineCauchySliceHolderWindowConst p M C a b theta
  have hM : 0 ≤ M := (wholeLineCauchyGlobalClamp_pos p u₀).le
  have hC : 0 ≤ C :=
    zero_le_one.trans (wholeLineCauchyStableCeiling_one_le hregime u₀)
  have ha : 0 < a := wholeLineCauchyGlobalStep_pos p u₀
  have hb : 0 ≤ b := (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
  have htheta0 : 0 < theta := by norm_num [theta]
  have htheta1 : theta < 1 := by norm_num [theta]
  have hH : 0 ≤ H :=
    wholeLineCauchySliceHolderWindowConst_nonneg p hM hC ha hb htheta1
  refine ⟨H, hH, ?_⟩
  intro t x y ht
  have ht0 : 0 ≤ t := ha.le.trans ht
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  have hqa : a ≤ q := by
    simpa [a, q] using wholeLineCauchyGlobalStep_le_localTime p u₀ ht
  have hqb : q ≤ b := by
    exact (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht0).le
  have hq0 : 0 < q := ha.trans_le hqa
  let z : Set.Icc (0 : ℝ) b := ⟨q, hq0.le, hqb⟩
  let w : WholeLineBUC := wholeLineCauchyGlobalDatum p u₀ n
  have hw := (wholeLineCauchyGlobalDatum_segment_bounds
    p hregime u₀ hu₀ n).1
  have hnorm : ‖w‖ ≤ C := by
    change ‖w.1‖ ≤ C
    apply (BoundedContinuousFunction.norm_le hC).2
    intro r
    rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 r)]
    exact hw.2 r
  have hraw := wholeLineCauchyBUCMildFixedPoint_slice_Ctheta_explicit
    p hM hb w (wholeLineCauchyGlobalSegmentTime_rate p u₀) z hq0
      htheta0 htheta1
  have hcoeff :
      wholeLineCauchySliceHolderConst p M w q theta ≤ H := by
    exact wholeLineCauchySliceHolderConst_le_window p hM hC hnorm ha
      ⟨hqa, hqb⟩ htheta1
  have hsegment :
      |(wholeLineCauchyGlobalSegment p u₀ n z).1 x -
          (wholeLineCauchyGlobalSegment p u₀ n z).1 y| ≤
        H * |x - y| ^ theta := by
    calc
      |(wholeLineCauchyGlobalSegment p u₀ n z).1 x -
          (wholeLineCauchyGlobalSegment p u₀ n z).1 y| ≤
          wholeLineCauchySliceHolderConst p M w q theta *
            |x - y| ^ theta := by
              simpa [wholeLineCauchyGlobalSegment, M, b, w, n, q, z]
                using hraw.2 x y
      _ ≤ H * |x - y| ^ theta :=
        mul_le_mul_of_nonneg_right hcoeff
          (Real.rpow_nonneg (abs_nonneg _) _)
  have heq := wholeLineCauchyGlobalBUC_eq_segment p u₀ ht0
  have heq' : wholeLineCauchyGlobalBUC p u₀ t =
      wholeLineCauchyGlobalSegment p u₀ n z := by
    simpa [n, q, z, b] using heq
  change |(wholeLineCauchyGlobalBUC p u₀ t).1 x -
      (wholeLineCauchyGlobalBUC p u₀ t).1 y| ≤ _
  rw [heq']
  simpa [theta] using hsegment
/-- The canonical global solution supplies the spatial equicontinuity half of
Step 4.  Translation to the wave frame does not change spatial distances. -/
theorem wholeLineCauchyGlobal_eventuallyUniformMovingFrameSpatialModulus
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (c : ℝ) {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V) :
    EventuallyUniformMovingFrameSpatialModulus 0
      (coMovingPath c (wholeLineCauchyGlobalU p u₀)) U := by
  rcases wholeLineCauchyGlobal_slice_holder_eventual p hregime u₀ hu₀ with
    ⟨H, hH, hholder⟩
  have hU := travelingWave_U_uniformContinuous hTW hreg.U_cont
  rw [Metric.uniformContinuous_iff] at hU
  intro ε hε
  obtain ⟨δU, hδU, hUmod⟩ := hU (ε / 2) (by positivity)
  let ρ : ℝ := ε / (2 * (H + 1))
  let δH : ℝ := ρ ^ 2
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hδH : 0 < δH := sq_pos_of_pos hρ
  have hHρ : H * ρ < ε / 2 := by
    have hfrac : H / (H + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    calc
      H * ρ = (ε / 2) * (H / (H + 1)) := by
        dsimp [ρ]
        field_simp [show H + 1 ≠ 0 by linarith]
      _ < (ε / 2) * 1 :=
        mul_lt_mul_of_pos_left hfrac (by positivity)
      _ = ε / 2 := by ring
  refine ⟨min δU δH, lt_min hδU hδH,
    wholeLineCauchyGlobalStep p u₀, ?_⟩
  intro t x y ht hxy
  have hxyU : dist x y < δU := by
    rw [Real.dist_eq]
    exact hxy.trans_le (min_le_left _ _)
  have hUxy : |U x - U y| < ε / 2 := by
    simpa [Real.dist_eq] using hUmod hxyU
  have hxyH : |x - y| < δH :=
    hxy.trans_le (min_le_right _ _)
  have hsqrt : Real.sqrt |x - y| < ρ := by
    have hsqrt' := Real.sqrt_lt_sqrt (abs_nonneg (x - y)) hxyH
    simpa [δH, Real.sqrt_sq hρ.le] using hsqrt'
  have hpow : H * |x - y| ^ (1 / 2 : ℝ) < ε / 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left hsqrt.le hH).trans_lt hHρ
  have huxy := hholder t (x + c * t) (y + c * t) ht
  have hshift : |(x + c * t) - (y + c * t)| = |x - y| := by
    congr 1
    ring
  rw [hshift] at huxy
  have huxy' :
      |wholeLineCauchyGlobalU p u₀ t (x + c * t) -
          wholeLineCauchyGlobalU p u₀ t (y + c * t)| < ε / 2 :=
    huxy.trans_lt hpow
  simp only [movingFrameError, coMovingPath, zero_mul, sub_zero]
  calc
    |(wholeLineCauchyGlobalU p u₀ t (x + c * t) - U x) -
        (wholeLineCauchyGlobalU p u₀ t (y + c * t) - U y)| ≤
        |wholeLineCauchyGlobalU p u₀ t (x + c * t) -
          wholeLineCauchyGlobalU p u₀ t (y + c * t)| +
          |U x - U y| := by
            calc
              _ = |(wholeLineCauchyGlobalU p u₀ t (x + c * t) -
                    wholeLineCauchyGlobalU p u₀ t (y + c * t)) -
                  (U x - U y)| := by ring_nf
              _ ≤ _ := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add huxy' hUxy
    _ = ε := by ring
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
open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyChiPosCeiling_zero (p : CMParams) (C : ℝ) :
    wholeLineCauchyChiPosCeiling p C 0 = C := by
  simp [wholeLineCauchyChiPosCeiling]
theorem wholeLineCauchyChiPosCeiling_MChi_le
    {p : CMParams} {C : ℝ} (hC : MChi p ≤ C) (t : ℝ) :
    MChi p ≤ wholeLineCauchyChiPosCeiling p C t := by
  unfold wholeLineCauchyChiPosCeiling
  have hmul : 0 ≤ (C - MChi p) * Real.exp (-p.α * t) :=
    mul_nonneg (sub_nonneg.mpr hC) (Real.exp_nonneg _)
  linarith
theorem wholeLineCauchyChiPosCeiling_le
    {p : CMParams} {C t : ℝ} (hC : MChi p ≤ C) (ht : 0 ≤ t) :
    wholeLineCauchyChiPosCeiling p C t ≤ C := by
  have hexp : Real.exp (-p.α * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [p.hα]
  unfold wholeLineCauchyChiPosCeiling
  nlinarith [sub_nonneg.mpr hC, Real.exp_pos (-p.α * t)]
theorem wholeLineCauchyChiPosCeiling_restart (p : CMParams) (C a s : ℝ) :
    wholeLineCauchyChiPosCeiling p (wholeLineCauchyChiPosCeiling p C a) s =
      wholeLineCauchyChiPosCeiling p C (a + s) := by
  simp only [wholeLineCauchyChiPosCeiling]
  have hexp : Real.exp (-p.α * a) * Real.exp (-p.α * s) = Real.exp (-p.α * (a + s)) := by
    rw [← Real.exp_add]; ring_nf
  have : (C - MChi p) * Real.exp (-p.α * a) * Real.exp (-p.α * s) =
         (C - MChi p) * Real.exp (-p.α * (a + s)) := by
    rw [mul_assoc, hexp]
  linarith
/-- Time continuity passes the chiPos ceiling to the closed construction
endpoint.  Mirrors `wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc`. -/
theorem wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Icc
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hC : MChi p ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineBUCTrajectoryExtend hT.le
        (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x ≤
          wholeLineCauchyChiPosCeiling p C t := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
  have hIco := wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Ico
    p hχ_pos hχ_lt halpha hM hT u₀ hsmall hstrip hC hinit
  have hjoint : Continuous (fun q : ℝ × ℝ =>
      (wholeLineBUCTrajectoryExtend hT.le U q.1).1 q.2) := by
    have hmap : Continuous
        (fun q : ℝ × ℝ => (Set.projIcc 0 T hT.le q.1, q.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    exact (wholeLineBUCTrajectory_jointContinuous U).comp hmap
  intro t ht x
  by_cases htT : t < T
  · simpa [U] using hIco t ⟨ht.1, htT⟩ x
  have hteq : t = T := by linarith [ht.2]
  subst t
  let f : ℝ → ℝ := fun s =>
    (wholeLineBUCTrajectoryExtend hT.le U s).1 x -
      wholeLineCauchyChiPosCeiling p C s
  have hfcont : Continuous f := by
    have hucont : Continuous (fun s =>
        (wholeLineBUCTrajectoryExtend hT.le U s).1 x) :=
      hjoint.comp (continuous_id.prodMk continuous_const)
    have hbcont : Continuous (wholeLineCauchyChiPosCeiling p C) := by
      change Continuous fun t =>
        MChi p + (C - MChi p) * Real.exp (-p.α * t)
      fun_prop
    exact hucont.sub hbcont
  have hlim : Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
    hfcont.continuousAt.tendsto.mono_left inf_le_left
  have hleft : ∀ᶠ s in 𝓝[<] T, s < T := self_mem_nhdsWithin
  have hposNhds : ∀ᶠ s in 𝓝 T, 0 < s := Ioi_mem_nhds hT
  have hpos : ∀ᶠ s in 𝓝[<] T, 0 < s :=
    hposNhds.filter_mono inf_le_left
  have hbound : ∀ᶠ s in 𝓝[<] T, f s ∈ Set.Iic 0 := by
    filter_upwards [hleft, hpos] with s hsT hs0
    exact sub_nonpos.mpr (by
      simpa [U] using hIco s ⟨hs0.le, hsT⟩ x)
  have hfT : f T ≤ 0 := Set.mem_Iic.mp
    (isClosed_Iic.mem_of_tendsto hlim hbound)
  have hfinal := sub_nonpos.mp hfT
  simpa [f, U] using hfinal
theorem wholeLineCauchyStepChiPosCeiling_MChi_le
    (p : CMParams) (u₀ : WholeLineBUC) {C : ℝ} (hC : MChi p ≤ C) (n : ℕ) :
    MChi p ≤ wholeLineCauchyStepChiPosCeiling p u₀ C n :=
  wholeLineCauchyChiPosCeiling_MChi_le hC _
theorem wholeLineCauchyStepChiPosCeiling_succ
    (p : CMParams) (u₀ : WholeLineBUC) (C : ℝ) (n : ℕ) :
    wholeLineCauchyChiPosCeiling p
        (wholeLineCauchyStepChiPosCeiling p u₀ C n)
        (wholeLineCauchyGlobalStep p u₀) =
      wholeLineCauchyStepChiPosCeiling p u₀ C (n + 1) := by
  rw [wholeLineCauchyStepChiPosCeiling, wholeLineCauchyChiPosCeiling_restart]
  unfold wholeLineCauchyStepChiPosCeiling
  congr 1
  push_cast [Nat.cast_add, Nat.cast_one]
  ring
/-- The chiPos ceiling is propagated through every recursive restart datum and
every complete canonical segment.
Mirrors `wholeLineCauchyGlobalDatum_segment_le_expCeiling`. -/
theorem wholeLineCauchyGlobalDatum_segment_le_chiPosCeiling
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : MChi p ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ n,
      (∀ x, (wholeLineCauchyGlobalDatum p u₀ n).1 x ≤
        wholeLineCauchyStepChiPosCeiling p u₀ C n) ∧
      (∀ z x, (wholeLineCauchyGlobalSegment p u₀ n z).1 x ≤
        wholeLineCauchyChiPosCeiling p
          (wholeLineCauchyStepChiPosCeiling p u₀ C n) z.1) := by
  intro n
  induction n with
  | zero =>
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ 0).1 x ≤
            wholeLineCauchyStepChiPosCeiling p u₀ C 0 := by
        intro x
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyStepChiPosCeiling,
          wholeLineCauchyChiPosCeiling_zero] using
          hinit x
      refine ⟨hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ 0).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Icc
        p hχ_pos hχ_lt halpha
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ 0)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        (wholeLineCauchyStepChiPosCeiling_MChi_le p u₀ hC 0) hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ 0) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
  | succ n ih =>
      let δ := wholeLineCauchyGlobalStep p u₀
      let zδ : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
        ⟨δ, (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            dsimp [δ, wholeLineCauchyGlobalStep]
            linarith [wholeLineCauchyGlobalSegmentTime_pos p u₀]⟩
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ (n + 1)).1 x ≤
            wholeLineCauchyStepChiPosCeiling p u₀ C (n + 1) := by
        intro x
        rw [← wholeLineCauchyStepChiPosCeiling_succ p u₀ C n]
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyGlobalSegment,
          zδ, δ] using ih.2 zδ x
      refine ⟨by simpa [Nat.succ_eq_add_one] using hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ (n + 1)).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Icc
        p hχ_pos hχ_lt halpha
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ (n + 1))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        (wholeLineCauchyStepChiPosCeiling_MChi_le p u₀ hC (n + 1)) hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ (n + 1)) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
/-- Quantitative global decay of the canonical solution toward the chiPos
ceiling MChi.  Mirrors `wholeLineCauchyGlobal_le_expCeiling_of_chi_nonpos`. -/
theorem wholeLineCauchyGlobal_le_chiPosCeiling_of_chi_pos
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : MChi p ≤ C) (hinit : ∀ x, u₀.1 x ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ wholeLineCauchyChiPosCeiling p C t := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let δ := wholeLineCauchyGlobalStep p u₀
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hbound :=
    (wholeLineCauchyGlobalDatum_segment_le_chiPosCeiling
      p hχ_pos hχ_lt halpha hregime u₀ hu₀ C hC hinit n).2 z x
  have heq := congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
  have heq' : (wholeLineCauchyGlobalBUC p u₀ t).1 x =
      (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    simpa [n, q, z] using heq
  have hrestart := wholeLineCauchyChiPosCeiling_restart p C
    ((n : ℝ) * δ) q
  change (wholeLineCauchyGlobalBUC p u₀ t).1 x ≤
    wholeLineCauchyChiPosCeiling p C t
  rw [heq']
  calc
    (wholeLineCauchyGlobalSegment p u₀ n z).1 x
        ≤ wholeLineCauchyChiPosCeiling p
            (wholeLineCauchyStepChiPosCeiling p u₀ C n) q := hbound
    _ = wholeLineCauchyChiPosCeiling p C (((n : ℝ) * δ) + q) := by
      simpa [wholeLineCauchyStepChiPosCeiling, δ] using hrestart
    _ = wholeLineCauchyChiPosCeiling p C t := by
      congr 1
      dsimp [q, n, δ, wholeLineCauchyGlobalLocalTime]
      ring
/-- The limsup of the canonical solution is at most MChi when χ>0.
Mirrors `wholeLineCauchyGlobal_uniformLimsupLe_one_of_chi_nonpos`. -/
theorem wholeLineCauchyGlobal_uniformLimsupLe_MChi_of_chi_pos
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x) :
    UniformLimsupLe (wholeLineCauchyGlobalU p u₀) (MChi p) := by
  let C : ℝ := max (MChi p) ‖u₀‖
  have hC : MChi p ≤ C := le_max_left _ _
  have hinit : ∀ x, u₀.1 x ≤ C := by
    intro x
    exact (WholeLineBUC.apply_le_norm u₀ x).trans (le_max_right _ _)
  have hα_pos : 0 < p.α := by linarith [p.hα]
  have hdecay : Tendsto (fun t : ℝ =>
      (C - MChi p) * Real.exp (-p.α * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ => Real.exp (-p.α * t)) atTop (𝓝 0) := by
      have : (fun t : ℝ => Real.exp (-p.α * t)) =
          (fun t : ℝ => Real.exp (-t)) ∘ (fun t : ℝ => p.α * t) := by
        ext t; simp [mul_comm p.α t]
      rw [this]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_atTop_atTop_of_monotone
          (fun a b h => by nlinarith)
          (fun b => ⟨b / p.α, le_of_eq (by field_simp)⟩))
    simpa using tendsto_const_nhds.mul hexp
  intro ε hε
  have hepsNhds : Set.Iio ε ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hε
  have hsmall : ∀ᶠ t : ℝ in atTop, (C - MChi p) * Real.exp (-p.α * t) < ε :=
    hdecay.eventually hepsNhds
  filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with t htε ht0
  intro x
  have hbound := wholeLineCauchyGlobal_le_chiPosCeiling_of_chi_pos
    p hχ_pos hχ_lt halpha hregime u₀ hu₀ C hC hinit ht0 x
  dsimp [wholeLineCauchyChiPosCeiling] at hbound
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The canonical global solution is bounded by the larger of `MChi p` and
the norm of its initial datum when `0 < p.χ < 1`. -/
theorem wholeLineCauchyGlobal_le_max_of_chi_pos
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ max (MChi p) ‖u₀‖ := by
  let C : ℝ := max (MChi p) ‖u₀‖
  have hC : MChi p ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  have hinit : ∀ y, u₀.1 y ≤ C := by
    intro y
    exact (WholeLineBUC.apply_le_norm u₀ y).trans (le_max_right _ _)
  exact
    (wholeLineCauchyGlobal_le_chiPosCeiling_of_chi_pos
      p hχ_pos hχ_lt halpha hregime u₀ hu₀ C hC hinit ht x).trans
      (wholeLineCauchyChiPosCeiling_le hC ht)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Every ceiling strictly above `MChi` has a strict critical ceiling-gap
margin, for any nonnegative resolver floor. -/
theorem chiPos_rectangle_ceiling_margin_pos_of_MChi_lt
    (p : CMParams) (hchi : 0 < p.χ) (hchi_one : p.χ < 1)
    (hcritical : p.α = p.m + p.γ - 1)
    {M ell : ℝ} (hMChi_lt : MChi p < M) (hell : 0 ≤ ell) :
    0 < M ^ p.α - 1 -
      p.χ * M ^ (p.m - 1) * (M ^ p.γ - ell ^ p.γ) := by
  have hMChi_pos : 0 < MChi p :=
    MChi_pos_of_chi_lt_one p hchi_one
  have hM_pos : 0 < M := hMChi_pos.trans hMChi_lt
  have halpha_pos : 0 < p.α := zero_lt_one.trans_le p.hα
  have hden_pos : 0 < 1 - p.χ := sub_pos.mpr hchi_one
  have hMChi_pow : (MChi p) ^ p.α = 1 / (1 - p.χ) :=
    MChi_rpow_alpha_eq_one_div_one_sub_chi p hchi.le hchi_one
  have hpow_lt : (MChi p) ^ p.α < M ^ p.α :=
    Real.rpow_lt_rpow hMChi_pos.le hMChi_lt halpha_pos
  have hroot : (1 - p.χ) * (MChi p) ^ p.α = 1 := by
    rw [hMChi_pow]
    field_simp
  have hlead : 1 < (1 - p.χ) * M ^ p.α := by
    have := mul_lt_mul_of_pos_left hpow_lt hden_pos
    linarith
  have hpow_combine :
      M ^ (p.m - 1) * M ^ p.γ = M ^ p.α := by
    rw [← Real.rpow_add hM_pos]
    congr 1
    linarith
  have htail : 0 ≤ p.χ * M ^ (p.m - 1) * ell ^ p.γ :=
    mul_nonneg
      (mul_nonneg hchi.le (Real.rpow_nonneg hM_pos.le _))
      (Real.rpow_nonneg hell _)
  have hpow_scaled :
      p.χ * M ^ (p.m - 1) * M ^ p.γ = p.χ * M ^ p.α := by
    calc
      p.χ * M ^ (p.m - 1) * M ^ p.γ =
          p.χ * (M ^ (p.m - 1) * M ^ p.γ) := mul_assoc _ _ _
      _ = p.χ * M ^ p.α := by rw [hpow_combine]
  calc
    0 < (1 - p.χ) * M ^ p.α - 1 +
        p.χ * M ^ (p.m - 1) * ell ^ p.γ := by linarith
    _ = M ^ p.α - 1 -
        p.χ * M ^ (p.m - 1) * (M ^ p.γ - ell ^ p.γ) := by
      rw [mul_sub, hpow_scaled]
      ring
/-- Any ceiling with the exceptional `m = 1` margin admits a small positive
floor on which the weighted rectangle reaction margin is strictly positive. -/
theorem exists_ell_with_positive_rectangle_floor_margin
    (p : CMParams) {M : ℝ}
    (hm_one_margin : p.m = 1 → p.χ * M ^ p.γ < 1) :
    ∃ ell : ℝ,
      0 < ell ∧ ell < 1 ∧
        0 < 1 - ell ^ p.α -
          p.χ * ell ^ (p.m - 1) * (M ^ p.γ - ell ^ p.γ) := by
  let phi : ℝ → ℝ := fun ell =>
    1 - ell ^ p.α -
      p.χ * ell ^ (p.m - 1) * (M ^ p.γ - ell ^ p.γ)
  have halpha_pos : 0 < p.α := zero_lt_one.trans_le p.hα
  have hgamma_pos : 0 < p.γ := zero_lt_one.trans_le p.hγ
  have hm_sub_nonneg : 0 ≤ p.m - 1 := sub_nonneg.mpr p.hm
  have hphi_zero : 0 < phi 0 := by
    by_cases hm : p.m = 1
    · have hmargin := sub_pos.mpr (hm_one_margin hm)
      simpa [phi, hm, Real.zero_rpow halpha_pos.ne',
        Real.zero_rpow hgamma_pos.ne'] using hmargin
    · have hm_sub_pos : 0 < p.m - 1 :=
        sub_pos.mpr (lt_of_le_of_ne p.hm (Ne.symm hm))
      simp [phi, Real.zero_rpow halpha_pos.ne',
        Real.zero_rpow hgamma_pos.ne', Real.zero_rpow hm_sub_pos.ne']
  have hpow_alpha : ContinuousAt (fun ell : ℝ => ell ^ p.α) 0 :=
    (Real.continuous_rpow_const halpha_pos.le).continuousAt
  have hpow_m_sub_one :
      ContinuousAt (fun ell : ℝ => ell ^ (p.m - 1)) 0 :=
    (Real.continuous_rpow_const hm_sub_nonneg).continuousAt
  have hpow_gamma : ContinuousAt (fun ell : ℝ => ell ^ p.γ) 0 :=
    (Real.continuous_rpow_const hgamma_pos.le).continuousAt
  have hcont : ContinuousAt phi 0 := by
    dsimp [phi]
    exact (continuousAt_const.sub hpow_alpha).sub
      ((continuousAt_const.mul hpow_m_sub_one).mul
        (continuousAt_const.sub hpow_gamma))
  have hpre : phi ⁻¹' Ioi 0 ∈ 𝓝 0 :=
    hcont (Ioi_mem_nhds hphi_zero)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨delta, hdelta, hball⟩
  let ell : ℝ := min (delta / 2) (1 / 2)
  have hell_pos : 0 < ell := by
    dsimp [ell]
    exact lt_min (by linarith) (by norm_num)
  have hell_delta : ell < delta :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hell_one : ell < 1 :=
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hell_mem : ell ∈ Metric.ball (0 : ℝ) delta := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hell_pos]
    exact hell_delta
  exact ⟨ell, hell_pos, hell_one, hball hell_mem⟩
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
/-- Arbitrary spatial translation version of the same heat-convolution
identity. -/
theorem wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatOp t f (x + d) =
      wholeLineCauchyHeatOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatOp modifiedSemigroup heatSemigroup
  congr 1
  let g : ℝ → ℝ := fun y => heatKernel t (x + d - y) * f y
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, heatKernel t (x + d - y) * f y) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  congr 2
  ring
/-- Arbitrary spatial translation also commutes with the kernel-gradient
operator. -/
theorem wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatGradOp t f (x + d) =
      wholeLineCauchyHeatGradOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatGradOp
  let g : ℝ → ℝ := fun y => Real.exp (-t) *
    (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, Real.exp (-t) *
      (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  rw [deriv_heatKernel_translated_left_global,
    deriv_heatKernel_translated_left_global]
  congr 2
  ring_nf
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
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- At every nonnegative time, the canonical global BUC slice is exactly the
canonical fixed point on its preferred segment, evaluated at the preferred
local time. -/
theorem wholeLineCauchyGlobalBUC_eq_fixedPoint_localTime
    (p : CMParams) (u₀ : WholeLineBUC) {t : ℝ} (ht : 0 ≤ t) :
    wholeLineCauchyGlobalBUC p u₀ t =
      wholeLineCauchyBUCMildFixedPoint p
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalDatum p u₀
          (wholeLineCauchyGlobalIndex p u₀ t))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        ⟨wholeLineCauchyGlobalLocalTime p u₀ t,
          wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
          (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩ := by
  simpa [wholeLineCauchyGlobalSegment] using
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
/-- Function-valued population version of
`wholeLineCauchyGlobalBUC_eq_fixedPoint_localTime`. -/
theorem wholeLineCauchyGlobalU_eq_fixedPoint_localTime
    (p : CMParams) (u₀ : WholeLineBUC) {t : ℝ} (ht : 0 ≤ t) :
    wholeLineCauchyGlobalU p u₀ t =
      (wholeLineCauchyBUCMildFixedPoint p
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalDatum p u₀
          (wholeLineCauchyGlobalIndex p u₀ t))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        ⟨wholeLineCauchyGlobalLocalTime p u₀ t,
          wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
          (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩).1 := by
  funext x
  simpa [wholeLineCauchyGlobalU] using congrArg
    (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_fixedPoint_localTime p u₀ ht)
/-- Exact moving-frame chart at a positive global time.  The fixed point is
read at the preferred local time.  The spatial argument is shifted by the
global segment base time, so its local moving coordinate lands at the same
laboratory point as the global moving coordinate. -/
theorem wholeLineCauchyGlobal_coMoving_eq_fixedPointCoMoving_localTime
    (p : CMParams) (u₀ : WholeLineBUC) {c t : ℝ} (ht : 0 < t) :
    coMovingPath c (wholeLineCauchyGlobalU p u₀) t =
      fun x =>
        wholeLineCauchyBUCMildFixedPointCoMovingPath p
          (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
          (wholeLineCauchyGlobalDatum p u₀
            (wholeLineCauchyGlobalIndex p u₀ t))
          (wholeLineCauchyGlobalSegmentTime_rate p u₀) c
          (wholeLineCauchyGlobalLocalTime p u₀ t)
          (x + c * ((wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
            wholeLineCauchyGlobalStep p u₀)) := by
  funext x
  have hq : wholeLineCauchyGlobalLocalTime p u₀ t ∈
      Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨(wholeLineCauchyGlobalLocalTime_pos p u₀ ht).le,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht.le).le⟩
  rw [wholeLineCauchyBUCMildFixedPointCoMovingPath_of_mem
    p (wholeLineCauchyGlobalClamp_pos p u₀).le
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
      (wholeLineCauchyGlobalDatum p u₀
        (wholeLineCauchyGlobalIndex p u₀ t))
      (wholeLineCauchyGlobalSegmentTime_rate p u₀) c
      (wholeLineCauchyGlobalLocalTime p u₀ t) _ hq]
  unfold coMovingPath
  rw [wholeLineCauchyGlobalU_eq_fixedPoint_localTime p u₀ ht.le]
  unfold wholeLineCauchyGlobalLocalTime
  have hcoord :
      x + c * t =
        x + c * ((wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
          wholeLineCauchyGlobalStep p u₀) +
          c * (t - (wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
            wholeLineCauchyGlobalStep p u₀) := by
    ring
  rw [hcoord]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact paper-facing wrapper: the canonical pair fills the strict positive
conjunct of `IsGlobalCauchySolutionFrom` from nonnegativity plus
`StrictlyPositiveAtLeft`, with no whole-line uniform floor assumption. -/
theorem wholeLineCauchyGlobal_isGlobalCauchySolutionFrom_of_posAtBot
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1) :
    IsGlobalCauchySolutionFrom p u₀.1
      (wholeLineCauchyGlobalU p u₀) (wholeLineCauchyGlobalV p u₀) := by
  refine ⟨wholeLineCauchyGlobal_isGlobalClassicalSolution
      p hregime u₀ hu₀,
    wholeLineCauchyGlobal_hasInitialDatum p u₀,
    wholeLineCauchyGlobal_hasUniformInitialTrace p u₀, ?_⟩
  intro t x ht
  exact wholeLineCauchyGlobal_pos_of_posAtBot
    p hregime u₀ hu₀ hleft ht x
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
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The physical truncated flux commutes with a spatial translation. -/
theorem wholeLineCauchyTruncatedFlux_comp_add_const
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (a x : ℝ) :
    wholeLineCauchyTruncatedFlux p M u (x + a) =
      wholeLineChemotaxisFlux p
        (fun y => wholeLineCauchyClampProfile M u (y + a)) x := by
  let q : ℝ → ℝ := wholeLineCauchyClampProfile M u
  have hq : IsCUnifBdd q :=
    wholeLineCauchyClampProfile_isCUnifBdd hM hu
  have hq0 : ∀ y, 0 ≤ q y := fun y =>
    (wholeLineCauchyClampProfile_mem_Icc hM u y).1
  unfold wholeLineCauchyTruncatedFlux wholeLineChemotaxisFlux
  change q (x + a) ^ p.m * deriv (frozenElliptic p q) (x + a) =
    q (x + a) ^ p.m *
      deriv (frozenElliptic p (fun y => q (y + a))) x
  rw [frozenElliptic_deriv_comp_add_const p hq hq0 a x]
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
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- Scalar absorption: multiplying a straddling power gap by `X^s` is dominated
by the gap at the raised exponent.  This is the core `m > 1` inequality. -/
theorem rpow_mul_gap_le_gap_add
    {L U s a : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) (h1U : 1 ≤ U)
    (hs : 0 ≤ s) (ha : 0 ≤ a) :
    U ^ s * (U ^ a - L ^ a) ≤ U ^ (a + s) - L ^ (a + s) := by
  have _ := ha
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one h1U
  have hUadd : U ^ (a + s) = U ^ a * U ^ s := by
    rw [Real.rpow_add hU]
  have hLadd : L ^ (a + s) = L ^ a * L ^ s := by
    rw [Real.rpow_add hL]
  have hLsUs : L ^ s ≤ U ^ s :=
    Real.rpow_le_rpow hL.le (hL1.trans h1U) hs
  have hLa : 0 ≤ L ^ a := Real.rpow_nonneg hL.le _
  have hkey : 0 ≤ L ^ a * (U ^ s - L ^ s) :=
    mul_nonneg hLa (sub_nonneg.mpr hLsUs)
  rw [hUadd, hLadd]
  nlinarith
end
end Chemotaxis.Paper3
end

section
open Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Floor-side absorption: the small-endpoint prefactor is dominated by the
large-endpoint one, then absorbed into the raised-exponent gap. -/
theorem chiPos_floor_prefactor_gap_le
    {L U s a : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) (h1U : 1 ≤ U)
    (hs : 0 ≤ s) (ha : 0 ≤ a) :
    L ^ s * (U ^ a - L ^ a) ≤ U ^ (a + s) - L ^ (a + s) := by
  have hLU : L ≤ U := hL1.trans h1U
  have hgap : 0 ≤ U ^ a - L ^ a :=
    sub_nonneg.mpr (Real.rpow_le_rpow hL.le hLU ha)
  have hpre : L ^ s ≤ U ^ s := Real.rpow_le_rpow hL.le hLU hs
  calc
    L ^ s * (U ^ a - L ^ a) ≤ U ^ s * (U ^ a - L ^ a) :=
      mul_le_mul_of_nonneg_right hpre hgap
    _ ≤ U ^ (a + s) - L ^ (a + s) :=
      Chemotaxis.Paper3.rpow_mul_gap_le_gap_add hL hL1 h1U hs ha
/-- Widening the exponent of a straddling gap only increases it. -/
theorem rpow_gap_mono_exponent
    {ℓ M β α : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (h1M : 1 ≤ M) (hβα : β ≤ α) :
    M ^ β - ℓ ^ β ≤ M ^ α - ℓ ^ α := by
  have hMpow : M ^ β ≤ M ^ α := Real.rpow_le_rpow_of_exponent_le h1M hβα
  have hℓpow : ℓ ^ α ≤ ℓ ^ β := Real.rpow_le_rpow_of_exponent_ge hℓ hℓ1 hβα
  linarith
/-- Supercritical form of the squeeze step: the critical equality
`α = m + γ - 1` can be relaxed to the paper's inequality `m + γ - 1 ≤ α`,
because widening the exponent only enlarges the straddling gap. -/
theorem chiPos_squeeze_gap_step_of_le
    {m γ α χ ℓ ℓ' M M' δ : ℝ}
    (hm : 1 ≤ m) (hγ : 1 ≤ γ) (hle : m + γ - 1 ≤ α)
    (hχ : 0 ≤ χ)
    (hℓ : 0 < ℓ) (hℓℓ' : ℓ ≤ ℓ') (hℓ'1 : ℓ' ≤ 1)
    (h1M' : 1 ≤ M') (hM'M : M' ≤ M)
    (hfloor : 1 - ℓ' ^ α ≤ χ * (ℓ' ^ (m - 1) * (M ^ γ - ℓ' ^ γ)) + δ)
    (hceil : M' ^ α - 1 ≤ χ * (M' ^ (m - 1) * (M' ^ γ - ℓ' ^ γ)) + δ) :
    M' ^ α - ℓ' ^ α ≤ 2 * χ * (M ^ α - ℓ ^ α) + 2 * δ := by
  have hℓ' : 0 < ℓ' := hℓ.trans_le hℓℓ'
  have h1M : (1 : ℝ) ≤ M := h1M'.trans hM'M
  have hs : (0 : ℝ) ≤ m - 1 := by linarith
  have ha : (0 : ℝ) ≤ γ := by linarith
  have hexp : γ + (m - 1) = m + γ - 1 := by ring
  have hα1 : (1 : ℝ) ≤ α := by linarith
  -- floor side: absorb at the critical exponent, then widen to α
  have hbound1 : ℓ' ^ (m - 1) * (M ^ γ - ℓ' ^ γ) ≤ M ^ α - ℓ' ^ α := by
    have habs := chiPos_floor_prefactor_gap_le hℓ' hℓ'1 h1M hs ha
    rw [hexp] at habs
    exact habs.trans (rpow_gap_mono_exponent hℓ' hℓ'1 h1M hle)
  -- ceiling side: absorb at the new ceiling, widen, then monotone in M' ≤ M
  have hbound2 : M' ^ (m - 1) * (M' ^ γ - ℓ' ^ γ) ≤ M ^ α - ℓ' ^ α := by
    have habs := Chemotaxis.Paper3.rpow_mul_gap_le_gap_add hℓ' hℓ'1 h1M' hs ha
    rw [hexp] at habs
    have hwide := rpow_gap_mono_exponent hℓ' hℓ'1 h1M' hle
    have hmono : M' ^ α ≤ M ^ α :=
      Real.rpow_le_rpow (by linarith) hM'M (by linarith)
    linarith
  have hfloorMono : ℓ ^ α ≤ ℓ' ^ α :=
    Real.rpow_le_rpow hℓ.le hℓℓ' (by linarith)
  have hgapMono : M ^ α - ℓ' ^ α ≤ M ^ α - ℓ ^ α := by linarith
  have hχb1 : χ * (ℓ' ^ (m - 1) * (M ^ γ - ℓ' ^ γ)) ≤
      χ * (M ^ α - ℓ ^ α) :=
    mul_le_mul_of_nonneg_left (hbound1.trans hgapMono) hχ
  have hχb2 : χ * (M' ^ (m - 1) * (M' ^ γ - ℓ' ^ γ)) ≤
      χ * (M ^ α - ℓ ^ α) :=
    mul_le_mul_of_nonneg_left (hbound2.trans hgapMono) hχ
  nlinarith [hfloor, hceil, hχb1, hχb2]
/-- Affine recurrence iterate: a sequence contracting by ratio `r < 1` with
additive defect `c` enters the `c/(1-r)`-neighborhood geometrically. -/
theorem affine_recurrence_iterate_le
    {g : ℕ → ℝ} {r c : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c)
    (hstep : ∀ k, g (k + 1) ≤ r * g k + c) (n : ℕ) :
    g n ≤ r ^ n * g 0 + c / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  induction n with
  | zero =>
    have : 0 ≤ c / (1 - r) := div_nonneg hc h1r.le
    simpa using by linarith
  | succ k ih =>
    have hmul : r * g k ≤ r * (r ^ k * g 0 + c / (1 - r)) :=
      mul_le_mul_of_nonneg_left ih hr0
    have hkey : r * (c / (1 - r)) + c = c / (1 - r) := by
      field_simp
      ring
    calc
      g (k + 1) ≤ r * g k + c := hstep k
      _ ≤ r * (r ^ k * g 0 + c / (1 - r)) + c := by linarith
      _ = r ^ (k + 1) * g 0 + (r * (c / (1 - r)) + c) := by ring
      _ = r ^ (k + 1) * g 0 + c / (1 - r) := by rw [hkey]
/-- Endgame: a value squeezed between the rectangle endpoints is within the
`α`-power gap of the equilibrium `1`. -/
theorem abs_sub_one_le_rpow_gap
    {α ℓ M u : ℝ}
    (hα : 1 ≤ α) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (h1M : 1 ≤ M)
    (hℓu : ℓ ≤ u) (huM : u ≤ M) :
    |u - 1| ≤ M ^ α - ℓ ^ α := by
  have hMα : M ≤ M ^ α := by
    have := Real.rpow_le_rpow_of_exponent_le h1M hα
    simpa using this
  have hℓα : ℓ ^ α ≤ ℓ := by
    have := Real.rpow_le_rpow_of_exponent_ge hℓ hℓ1 hα
    simpa using this
  have h1Mα : (1 : ℝ) ≤ M ^ α := by
    calc (1 : ℝ) ≤ M := h1M
    _ ≤ M ^ α := hMα
  have hℓα1 : ℓ ^ α ≤ 1 := hℓα.trans hℓ1
  rw [abs_le]
  constructor <;> nlinarith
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
open Filter Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A sequence satisfying the squeeze recurrence enters every neighborhood
strictly larger than its stationary affine error. -/
theorem exists_index_affine_recurrence_lt
    {g : ℕ → ℝ} {r c epsilon : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c)
    (hstep : ∀ k, g (k + 1) ≤ r * g k + c)
    (hepsilon : c / (1 - r) < epsilon) :
    ∃ n, g n < epsilon := by
  have hpow : Tendsto (fun n : ℕ => r ^ n * g 0) atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (g 0)
  have hroom : 0 < epsilon - c / (1 - r) := by linarith
  have hnear : Set.Iio (epsilon - c / (1 - r)) ∈ nhds (0 : ℝ) :=
    Iio_mem_nhds hroom
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpow.eventually hnear)
  refine ⟨N, ?_⟩
  have hbound := affine_recurrence_iterate_le hr0 hr1 hc hstep N
  linarith [hN N le_rfl]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosFloorGap_critical
    {p : CMParams} {M x : ℝ} (hcritical : p.α = p.m + p.γ - 1)
    (hx : 0 < x) :
    chiPosFloorGap p M x =
      1 - (1 - p.χ) * x ^ p.α - p.χ * M ^ p.γ * x ^ (p.m - 1) := by
  have hpow : x ^ (p.m - 1) * x ^ p.γ = x ^ p.α := by
    rw [← Real.rpow_add hx]
    congr 1
    linarith
  unfold chiPosFloorGap
  rw [mul_sub]
  rw [hpow]
  ring
theorem chiPosCeilingGap_critical
    {p : CMParams} {ell x : ℝ} (hcritical : p.α = p.m + p.γ - 1)
    (hx : 0 < x) :
    chiPosCeilingGap p ell x =
      (1 - p.χ) * x ^ p.α + p.χ * ell ^ p.γ * x ^ (p.m - 1) - 1 := by
  have hpow : x ^ (p.m - 1) * x ^ p.γ = x ^ p.α := by
    rw [← Real.rpow_add hx]
    congr 1
    linarith
  unfold chiPosCeilingGap
  rw [mul_sub]
  rw [hpow]
  ring
theorem chiPosFloorGap_strictAntiOn_Ioi
    {p : CMParams} {M : ℝ} (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1) (hM : 0 ≤ M) :
    StrictAntiOn (chiPosFloorGap p M) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hαpos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hpowα : x ^ p.α < y ^ p.α :=
    Real.rpow_lt_rpow hx.le hxy hαpos
  have hpowm : x ^ (p.m - 1) ≤ y ^ (p.m - 1) :=
    Real.rpow_le_rpow hx.le hxy.le hm1
  have hlead :
      (1 - p.χ) * x ^ p.α < (1 - p.χ) * y ^ p.α :=
    mul_lt_mul_of_pos_left hpowα (sub_pos.mpr hχ1)
  have htail :
      p.χ * M ^ p.γ * x ^ (p.m - 1) ≤
        p.χ * M ^ p.γ * y ^ (p.m - 1) :=
    mul_le_mul_of_nonneg_left hpowm
      (mul_nonneg hχ0 (Real.rpow_nonneg hM _))
  rw [chiPosFloorGap_critical hcritical hx,
    chiPosFloorGap_critical hcritical hy]
  linarith
theorem chiPosCeilingGap_strictMonoOn_Ioi
    {p : CMParams} {ell : ℝ} (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1) (hell : 0 ≤ ell) :
    StrictMonoOn (chiPosCeilingGap p ell) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hαpos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hpowα : x ^ p.α < y ^ p.α :=
    Real.rpow_lt_rpow hx.le hxy hαpos
  have hpowm : x ^ (p.m - 1) ≤ y ^ (p.m - 1) :=
    Real.rpow_le_rpow hx.le hxy.le hm1
  have hlead :
      (1 - p.χ) * x ^ p.α < (1 - p.χ) * y ^ p.α :=
    mul_lt_mul_of_pos_left hpowα (sub_pos.mpr hχ1)
  have htail :
      p.χ * ell ^ p.γ * x ^ (p.m - 1) ≤
        p.χ * ell ^ p.γ * y ^ (p.m - 1) :=
    mul_le_mul_of_nonneg_left hpowm
      (mul_nonneg hχ0 (Real.rpow_nonneg hell _))
  rw [chiPosCeilingGap_critical hcritical hx,
    chiPosCeilingGap_critical hcritical hy]
  linarith
theorem chiPosFloorGap_continuous (p : CMParams) (M : ℝ) :
    Continuous (chiPosFloorGap p M) := by
  have hα : Continuous (fun x : ℝ => x ^ p.α) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hα)
  have hm : Continuous (fun x : ℝ => x ^ (p.m - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr p.hm)
  have hγ : Continuous (fun x : ℝ => x ^ p.γ) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hγ)
  unfold chiPosFloorGap
  exact (continuous_const.sub hα).sub
    (continuous_const.mul (hm.mul (continuous_const.sub hγ)))
theorem chiPosCeilingGap_continuous (p : CMParams) (ell : ℝ) :
    Continuous (chiPosCeilingGap p ell) := by
  have hα : Continuous (fun x : ℝ => x ^ p.α) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hα)
  have hm : Continuous (fun x : ℝ => x ^ (p.m - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr p.hm)
  have hγ : Continuous (fun x : ℝ => x ^ p.γ) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hγ)
  unfold chiPosCeilingGap
  exact (hα.sub continuous_const).sub
    (continuous_const.mul (hm.mul (hγ.sub continuous_const)))
/-- For a continuous strictly decreasing function which crosses zero on an
interval, choose two ordered points on the positive side of the root; the
first residual is at most the prescribed error. -/
theorem exists_two_floor_targets
    {f : ℝ → ℝ} {lo hi δ : ℝ}
    (hlohi : lo < hi) (hδ : 0 < δ)
    (hcont : ContinuousOn f (Set.Icc lo hi))
    (_hanti : StrictAntiOn f (Set.Icc lo hi))
    (hlo : 0 < f lo) (hhi : f hi ≤ 0) :
    ∃ L Lraw, lo < L ∧ L < Lraw ∧ Lraw ≤ hi ∧
      0 < f Lraw ∧ f L ≤ δ := by
  let eta : ℝ := min (f lo / 2) (δ / 2)
  have heta : 0 < eta := lt_min (half_pos hlo) (half_pos hδ)
  have heta_lo : eta < f lo :=
    (min_le_left (f lo / 2) (δ / 2)).trans_lt (half_lt_self hlo)
  have heta_delta : eta ≤ δ := by
    calc eta ≤ δ / 2 := min_le_right _ _
      _ ≤ δ := by linarith
  have heta_mem : eta ∈ Set.Icc (f hi) (f lo) :=
    ⟨hhi.trans heta.le, heta_lo.le⟩
  rcases (intermediate_value_Icc' hlohi.le hcont) heta_mem with
    ⟨L, hLmem, hLval⟩
  have hloL : lo < L := by
    rcases hLmem.1.eq_or_lt with hEq | hlt
    · subst L
      linarith [hLval]
    · exact hlt
  have hcontL : ContinuousOn f (Set.Icc L hi) :=
    hcont.mono (by
      intro x hx
      exact ⟨hLmem.1.trans hx.1, hx.2⟩)
  have heta2_mem : eta / 2 ∈ Set.Icc (f hi) (f L) := by
    rw [hLval]
    exact ⟨hhi.trans (half_pos heta).le, (half_le_self heta.le)⟩
  rcases (intermediate_value_Icc' hLmem.2 hcontL) heta2_mem with
    ⟨Lraw, hLrawmem, hLrawval⟩
  have hLLraw : L < Lraw := by
    rcases hLrawmem.1.eq_or_lt with hEq | hlt
    · subst Lraw
      linarith [hLrawval, hLval]
    · exact hlt
  refine ⟨L, Lraw, hloL, hLLraw, hLrawmem.2, ?_, ?_⟩
  · rw [hLrawval]
    exact half_pos heta
  · rw [hLval]
    exact heta_delta
/-- Increasing counterpart of `exists_two_floor_targets`. -/
theorem exists_two_ceiling_targets
    {f : ℝ → ℝ} {lo hi δ : ℝ}
    (hlohi : lo < hi) (hδ : 0 < δ)
    (hcont : ContinuousOn f (Set.Icc lo hi))
    (_hmono : StrictMonoOn f (Set.Icc lo hi))
    (hlo : f lo ≤ 0) (hhi : 0 < f hi) :
    ∃ Araw A, lo ≤ Araw ∧ Araw < A ∧ A < hi ∧
      0 < f Araw ∧ f A ≤ δ := by
  let eta : ℝ := min (f hi / 2) (δ / 2)
  have heta : 0 < eta := lt_min (half_pos hhi) (half_pos hδ)
  have heta_hi : eta < f hi :=
    (min_le_left (f hi / 2) (δ / 2)).trans_lt (half_lt_self hhi)
  have heta_delta : eta ≤ δ := by
    calc eta ≤ δ / 2 := min_le_right _ _
      _ ≤ δ := by linarith
  have heta_mem : eta ∈ Set.Icc (f lo) (f hi) :=
    ⟨hlo.trans heta.le, heta_hi.le⟩
  rcases (intermediate_value_Icc hlohi.le hcont) heta_mem with
    ⟨A, hAmem, hAval⟩
  have hAhi : A < hi := by
    rcases hAmem.2.eq_or_lt with hEq | hlt
    · subst A
      linarith [hAval]
    · exact hlt
  have hcontA : ContinuousOn f (Set.Icc lo A) :=
    hcont.mono (by
      intro x hx
      exact ⟨hx.1, hx.2.trans hAmem.2⟩)
  have heta2_mem : eta / 2 ∈ Set.Icc (f lo) (f A) := by
    rw [hAval]
    exact ⟨hlo.trans (half_pos heta).le, half_le_self heta.le⟩
  rcases (intermediate_value_Icc hAmem.1 hcontA) heta2_mem with
    ⟨Araw, hArawmem, hArawval⟩
  have hArawA : Araw < A := by
    rcases hArawmem.2.eq_or_lt with hEq | hlt
    · subst Araw
      linarith [hArawval, hAval]
    · exact hlt
  refine ⟨Araw, A, hArawmem.1, hArawA, hAhi, ?_, ?_⟩
  · rw [hArawval]
    exact half_pos heta
  · rw [hAval]
    exact heta_delta
theorem exists_chiPos_floor_targets
    {p : CMParams} {ell M δ : ℝ}
    (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hell : 0 < ell) (hell1 : ell < 1) (h1M : 1 ≤ M)
    (hmargin : 0 < chiPosFloorGap p M ell) (hδ : 0 < δ) :
    ∃ L Lraw, ell < L ∧ L < Lraw ∧ Lraw ≤ 1 ∧
      0 < chiPosFloorGap p M Lraw ∧ chiPosFloorGap p M L ≤ δ := by
  apply exists_two_floor_targets hell1 hδ
      ((chiPosFloorGap_continuous p M).continuousOn)
  · exact (chiPosFloorGap_strictAntiOn_Ioi hcritical hχ0 hχ1
      (zero_le_one.trans h1M)).mono (by
      intro x hx
      exact hell.trans_le hx.1)
  · exact hmargin
  · rw [chiPosFloorGap_critical hcritical zero_lt_one]
    have hMpow : 1 ≤ M ^ p.γ := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow zero_le_one h1M (zero_le_one.trans p.hγ)
    simp only [Real.one_rpow]
    nlinarith
theorem exists_chiPos_ceiling_targets
    {p : CMParams} {ell M δ : ℝ}
    (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hell : 0 < ell) (hell1 : ell < 1) (h1M : 1 < M)
    (hmargin : 0 < chiPosCeilingGap p ell M) (hδ : 0 < δ) :
    ∃ Araw A, 1 ≤ Araw ∧ Araw < A ∧ A < M ∧
      0 < chiPosCeilingGap p ell Araw ∧ chiPosCeilingGap p ell A ≤ δ := by
  apply exists_two_ceiling_targets h1M hδ
      ((chiPosCeilingGap_continuous p ell).continuousOn)
  · exact (chiPosCeilingGap_strictMonoOn_Ioi hcritical hχ0 hχ1 hell.le).mono (by
      intro x hx
      exact zero_lt_one.trans_le hx.1)
  · rw [chiPosCeilingGap_critical hcritical zero_lt_one]
    have hellpow : ell ^ p.γ < 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_lt_rpow hell.le hell1 (lt_of_lt_of_le zero_lt_one p.hγ)
    simp only [Real.one_rpow]
    nlinarith
  · exact hmargin
theorem chiPosFloorGap_le_iff_target_inequality
    {p : CMParams} {M L δ : ℝ} :
    chiPosFloorGap p M L ≤ δ ↔
      1 - L ^ p.α ≤
        p.χ * (L ^ (p.m - 1) * (M ^ p.γ - L ^ p.γ)) + δ := by
  unfold chiPosFloorGap
  constructor <;> intro h <;> linarith
theorem chiPosCeilingGap_le_iff_target_inequality
    {p : CMParams} {ell A δ : ℝ} :
    chiPosCeilingGap p ell A ≤ δ ↔
      A ^ p.α - 1 ≤
        p.χ * (A ^ (p.m - 1) * (A ^ p.γ - ell ^ p.γ)) + δ := by
  unfold chiPosCeilingGap
  constructor <;> intro h <;> linarith
/-- Lowering the resolver ceiling can only increase the floor residual. -/
theorem chiPosFloorGap_anti_resolver_ceiling
    {p : CMParams} {x M' M : ℝ}
    (hχ0 : 0 ≤ p.χ) (hx : 0 ≤ x) (hM' : 0 ≤ M') (hM'M : M' ≤ M) :
    chiPosFloorGap p M x ≤ chiPosFloorGap p M' x := by
  have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hMpow : M' ^ p.γ ≤ M ^ p.γ :=
    Real.rpow_le_rpow hM' hM'M (zero_le_one.trans p.hγ)
  have hxpow : 0 ≤ x ^ (p.m - 1) := Real.rpow_nonneg hx _
  unfold chiPosFloorGap
  have hprod :
      x ^ (p.m - 1) * (M' ^ p.γ - x ^ p.γ) ≤
        x ^ (p.m - 1) * (M ^ p.γ - x ^ p.γ) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hMpow _) hxpow
  nlinarith [mul_le_mul_of_nonneg_left hprod hχ0]
/-- Raising the resolver floor can only increase the ceiling residual. -/
theorem chiPosCeilingGap_mono_resolver_floor
    {p : CMParams} {ell ell' x : ℝ}
    (hχ0 : 0 ≤ p.χ) (hell : 0 ≤ ell) (hellell' : ell ≤ ell')
    (hx : 0 ≤ x) :
    chiPosCeilingGap p ell x ≤ chiPosCeilingGap p ell' x := by
  have hellpow : ell ^ p.γ ≤ ell' ^ p.γ :=
    Real.rpow_le_rpow hell hellell' (zero_le_one.trans p.hγ)
  have hxpow : 0 ≤ x ^ (p.m - 1) := Real.rpow_nonneg hx _
  unfold chiPosCeilingGap
  have hprod :
      x ^ (p.m - 1) * (x ^ p.γ - ell' ^ p.γ) ≤
        x ^ (p.m - 1) * (x ^ p.γ - ell ^ p.γ) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hellpow _) hxpow
  nlinarith [mul_le_mul_of_nonneg_left hprod hχ0]
/-- Coupled target selection for a full rectangle round.  The old endpoint
strict margins propagate to strict margins for the new rectangle `[L,A]`. -/
theorem exists_chiPos_rectangle_round_targets
    {p : CMParams} {ell M δ : ℝ}
    (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hell : 0 < ell) (hell1 : ell < 1) (h1M : 1 < M)
    (hfloorMargin : 0 < chiPosFloorGap p M ell)
    (hceilingMargin : 0 < chiPosCeilingGap p ell M)
    (hδ : 0 < δ) :
    Nonempty (ChiPosRectangleRoundTargets p ell M δ) := by
  rcases exists_chiPos_floor_targets hcritical hχ0 hχ1 hell hell1 h1M.le
      hfloorMargin hδ with
    ⟨L, Lraw, hellL, hLLraw, hLraw1, hfloorRaw, hfloorδgap⟩
  have hceilMarginL : 0 < chiPosCeilingGap p L M :=
    hceilingMargin.trans_le
      (chiPosCeilingGap_mono_resolver_floor hχ0 hell.le hellL.le
        (zero_le_one.trans h1M.le))
  rcases exists_chiPos_ceiling_targets hcritical hχ0 hχ1
      (hell.trans hellL) (hLLraw.trans_le hLraw1) h1M
      hceilMarginL hδ with
    ⟨Araw, A, h1Araw, hArawA, hAM, hceilRaw, hceilδgap⟩
  have hfloorAtL : 0 < chiPosFloorGap p M L := by
    have hLpos : L ∈ Set.Ioi (0 : ℝ) := hell.trans hellL
    have hLrawpos : Lraw ∈ Set.Ioi (0 : ℝ) := hLpos.trans hLLraw
    exact hfloorRaw.trans
      (chiPosFloorGap_strictAntiOn_Ioi hcritical hχ0 hχ1
        (zero_le_one.trans h1M.le)
        hLpos hLrawpos hLLraw)
  have hA0 : 0 ≤ A := zero_le_one.trans (h1Araw.trans hArawA.le)
  have hnextFloor : 0 < chiPosFloorGap p A L :=
    hfloorAtL.trans_le
      (chiPosFloorGap_anti_resolver_ceiling hχ0 (hell.trans hellL).le
        hA0 hAM.le)
  have hnextCeil : 0 < chiPosCeilingGap p L A := by
    have hArawpos : Araw ∈ Set.Ioi (0 : ℝ) := zero_lt_one.trans_le h1Araw
    have hApos : A ∈ Set.Ioi (0 : ℝ) := hArawpos.trans hArawA
    exact hceilRaw.trans
      (chiPosCeilingGap_strictMonoOn_Ioi hcritical hχ0 hχ1
        (hell.trans hellL).le
        hArawpos hApos hArawA)
  exact ⟨
    { L := L
      Lraw := Lraw
      Araw := Araw
      A := A
      ell_lt_L := hellL
      L_lt_Lraw := hLLraw
      Lraw_le_one := hLraw1
      one_le_Araw := h1Araw
      Araw_lt_A := hArawA
      A_lt_M := hAM
      floor_raw_margin := hfloorRaw
      floor_delta :=
        chiPosFloorGap_le_iff_target_inequality.mp hfloorδgap
      ceiling_raw_margin := hceilRaw
      ceiling_delta :=
        chiPosCeilingGap_le_iff_target_inequality.mp hceilδgap
      next_floor_margin := hnextFloor
      next_ceiling_margin := hnextCeil }⟩
theorem chiPosRectangleFloorRate_pos
    {p : CMParams} {M C L : ℝ}
    (hC : 0 < C) (hCL : C < L) (hgap : 0 < chiPosFloorGap p M L) :
    0 < chiPosRectangleFloorRate p M C L := by
  unfold chiPosRectangleFloorRate
  exact div_pos (mul_pos hC hgap) (by linarith)
theorem chiPosRectangleCeilingRate_pos
    {p : CMParams} {ell A D : ℝ}
    (hA : 0 < A) (hAD : A < D) (hgap : 0 < chiPosCeilingGap p ell A) :
    0 < chiPosRectangleCeilingRate p ell A D := by
  unfold chiPosRectangleCeilingRate
  exact div_pos (mul_pos hA hgap) (by linarith)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Constant time extension commutes with a fixed spatial translation. -/
theorem wholeLineBUCTrajectoryExtend_spatialTranslate
    {T s d : ℝ} (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T) :
    wholeLineBUCTrajectoryExtend hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) s =
      wholeLineBUCTranslate d (wholeLineBUCTrajectoryExtend hT U s) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  rfl
/-- The totalized modified heat flow commutes with spatial translation. -/
theorem wholeLineCauchyHeatBUCTotal_spatialTranslate
    (t d : ℝ) (u : WholeLineBUC) :
    wholeLineCauchyHeatBUCTotal t (wholeLineBUCTranslate d u) =
      wholeLineBUCTranslate d (wholeLineCauchyHeatBUCTotal t u) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  by_cases ht : 0 < t
  · simp only [wholeLineCauchyHeatBUCTotal, dif_pos ht,
      wholeLineCauchyHeatBUC_apply, wholeLineBUCTranslate_apply]
    exact (wholeLineCauchyHeatOp_eval_shift_eq_input_shift t d u.1 x).symm
  · simp [wholeLineCauchyHeatBUCTotal, ht]
/-- The totalized modified heat-gradient flow commutes with spatial
translation. -/
theorem wholeLineCauchyHeatGradientBUCTotal_spatialTranslate
    (t d : ℝ) (u : WholeLineBUC) :
    wholeLineCauchyHeatGradientBUCTotal t (wholeLineBUCTranslate d u) =
      wholeLineBUCTranslate d (wholeLineCauchyHeatGradientBUCTotal t u) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  by_cases ht : 0 < t
  · simp only [wholeLineCauchyHeatGradientBUCTotal, dif_pos ht,
      wholeLineCauchyHeatGradientBUC_apply, wholeLineBUCTranslate_apply]
    exact (wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift t d u.1 x).symm
  · simp [wholeLineCauchyHeatGradientBUCTotal, ht,
      wholeLineBUCTranslate_apply]
/-- The truncated chemotactic flux commutes with spatial translation. -/
theorem wholeLineCauchyTruncatedFluxBUC_spatialTranslate
    (p : CMParams) {M d : ℝ} (hM : 0 ≤ M) (u : WholeLineBUC) :
    wholeLineCauchyTruncatedFluxBUC p M hM
        (wholeLineBUCTranslate d u) =
      wholeLineBUCTranslate d
        (wholeLineCauchyTruncatedFluxBUC p M hM u) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  simp only [wholeLineCauchyTruncatedFluxBUC_apply,
    wholeLineBUCTranslate_apply]
  exact (wholeLineCauchyTruncatedFlux_comp_add_const p hM
            (WholeLineBUC.isCUnifBdd u) d x).symm
/-- The truncated shifted reaction commutes with spatial translation. -/
theorem wholeLineCauchyTruncatedReactionBUC_spatialTranslate
    (p : CMParams) {M d : ℝ} (hM : 0 ≤ M) (u : WholeLineBUC) :
    wholeLineCauchyTruncatedReactionBUC p M hM
        (wholeLineBUCTranslate d u) =
      wholeLineBUCTranslate d
        (wholeLineCauchyTruncatedReactionBUC p M hM u) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  simp only [wholeLineCauchyTruncatedReactionBUC_apply,
    wholeLineBUCTranslate_apply]
  rfl
/-- The compact-trajectory flux source commutes with a fixed spatial
translation. -/
theorem wholeLineCauchyFluxSourceTrajectory_spatialTranslate
    (p : CMParams) {M T d s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyFluxSourceTrajectory p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) s =
      wholeLineBUCTranslate d
        (wholeLineCauchyFluxSourceTrajectory p hM hT U s) := by
  unfold wholeLineCauchyFluxSourceTrajectory
  rw [wholeLineBUCTrajectoryExtend_spatialTranslate]
  exact wholeLineCauchyTruncatedFluxBUC_spatialTranslate p hM _
/-- The compact-trajectory reaction source commutes with a fixed spatial
translation. -/
theorem wholeLineCauchyReactionSourceTrajectory_spatialTranslate
    (p : CMParams) {M T d s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyReactionSourceTrajectory p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) s =
      wholeLineBUCTranslate d
        (wholeLineCauchyReactionSourceTrajectory p hM hT U s) := by
  unfold wholeLineCauchyReactionSourceTrajectory
  rw [wholeLineBUCTrajectoryExtend_spatialTranslate]
  exact wholeLineCauchyTruncatedReactionBUC_spatialTranslate p hM _
/-- The gradient Duhamel integrand is spatially translation covariant. -/
theorem wholeLineCauchyGradientBUCIntegrand_spatialTranslate
    (p : CMParams) {M T d t s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyGradientBUCIntegrand p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) t s =
      wholeLineBUCTranslate d
        (wholeLineCauchyGradientBUCIntegrand p hM hT U t s) := by
  unfold wholeLineCauchyGradientBUCIntegrand
  rw [wholeLineCauchyFluxSourceTrajectory_spatialTranslate]
  exact wholeLineCauchyHeatGradientBUCTotal_spatialTranslate _ _ _
/-- The value Duhamel integrand is spatially translation covariant. -/
theorem wholeLineCauchyValueBUCIntegrand_spatialTranslate
    (p : CMParams) {M T d t s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyValueBUCIntegrand p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) t s =
      wholeLineBUCTranslate d
        (wholeLineCauchyValueBUCIntegrand p hM hT U t s) := by
  unfold wholeLineCauchyValueBUCIntegrand
  rw [wholeLineCauchyReactionSourceTrajectory_spatialTranslate]
  exact wholeLineCauchyHeatBUCTotal_spatialTranslate _ _ _
/-- A fixed BUC translation commutes with Bochner interval integration. -/
theorem wholeLineBUCTranslate_intervalIntegral
    {a b d : ℝ} {F : ℝ → WholeLineBUC}
    (hF : IntervalIntegrable F volume a b) :
    wholeLineBUCTranslate d (∫ s in a..b, F s) =
      ∫ s in a..b, wholeLineBUCTranslate d (F s) := by
  have hcomm :
      (∫ s in a..b, wholeLineBUCTranslateCLM d (F s)) =
        wholeLineBUCTranslateCLM d (∫ s in a..b, F s) :=
    @ContinuousLinearMap.intervalIntegral_comp_comm
      ℝ WholeLineBUC WholeLineBUC
      WholeLineBUC.normedAddCommGroup inferInstance
      a b volume F
      inferInstance inferInstance WholeLineBUC.normedAddCommGroup
      inferInstance inferInstance
      wholeLineBUCMetricCompleteSpace wholeLineBUCMetricCompleteSpace
      (wholeLineBUCTranslateCLM d) hF
  simpa only [wholeLineBUCTranslateCLM_apply] using hcomm.symm
/-- The gradient Duhamel leg commutes with a fixed spatial translation. -/
theorem wholeLineCauchyGradientDuhamelBUC_spatialTranslate
    (p : CMParams) {M T d t : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (ht : 0 ≤ t) :
    wholeLineCauchyGradientDuhamelBUC p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) t =
      wholeLineBUCTranslate d
        (wholeLineCauchyGradientDuhamelBUC p hM hT U t) := by
  unfold wholeLineCauchyGradientDuhamelBUC
  rw [wholeLineBUCTranslate_intervalIntegral
    (wholeLineCauchyGradientBUCIntegrand_intervalIntegrable
      p hM hT U ht)]
  apply intervalIntegral.integral_congr
  intro s _
  exact wholeLineCauchyGradientBUCIntegrand_spatialTranslate
    p hM hT U
/-- The value Duhamel leg commutes with a fixed spatial translation. -/
theorem wholeLineCauchyValueDuhamelBUC_spatialTranslate
    (p : CMParams) {M T d t : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (ht : 0 ≤ t) :
    wholeLineCauchyValueDuhamelBUC p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) t =
      wholeLineBUCTranslate d
        (wholeLineCauchyValueDuhamelBUC p hM hT U t) := by
  unfold wholeLineCauchyValueDuhamelBUC
  rw [wholeLineBUCTranslate_intervalIntegral
    (wholeLineCauchyValueBUCIntegrand_intervalIntegrable
      p hM hT U ht)]
  apply intervalIntegral.integral_congr
  intro s _
  exact wholeLineCauchyValueBUCIntegrand_spatialTranslate
    p hM hT U
/-- The full truncated BUC mild map is covariant under a fixed spatial
translation of both datum and trajectory. -/
theorem wholeLineCauchyBUCMildMap_spatialTranslate
    (p : CMParams) {M T d : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyBUCMildMap p hM hT (wholeLineBUCTranslate d u₀)
        (wholeLineBUCTrajectorySpatialTranslate hT d U) =
      wholeLineBUCTrajectorySpatialTranslate hT d
        (wholeLineCauchyBUCMildMap p hM hT u₀ U) := by
  apply ContinuousMap.ext
  intro z
  simp only [wholeLineCauchyBUCMildMap_apply]
  rw [wholeLineCauchyHeatBUCTotal_spatialTranslate]
  rw [wholeLineCauchyGradientDuhamelBUC_spatialTranslate
    p hM hT U z.2.1]
  rw [wholeLineCauchyValueDuhamelBUC_spatialTranslate
    p hM hT U z.2.1]
  change
    wholeLineBUCTranslate d (wholeLineCauchyHeatBUCTotal z.1 u₀) +
          (-p.χ) • wholeLineBUCTranslate d
            (wholeLineCauchyGradientDuhamelBUC p hM hT U z.1) +
        wholeLineBUCTranslate d
          (wholeLineCauchyValueDuhamelBUC p hM hT U z.1) =
      wholeLineBUCTranslate d
        (wholeLineCauchyHeatBUCTotal z.1 u₀ +
            (-p.χ) • wholeLineCauchyGradientDuhamelBUC p hM hT U z.1 +
          wholeLineCauchyValueDuhamelBUC p hM hT U z.1)
  rw [wholeLineBUCTranslate_add, wholeLineBUCTranslate_add,
    wholeLineBUCTranslate_smul]
/-- Spatial covariance of the canonical Banach fixed point. -/
theorem wholeLineCauchyBUCMildFixedPoint_spatialTranslate
    (p : CMParams) {M T d : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1) :
    wholeLineCauchyBUCMildFixedPoint p hM hT
        (wholeLineBUCTranslate d u₀) hsmall =
      wholeLineBUCTrajectorySpatialTranslate hT d
        (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) := by
  let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let V := wholeLineBUCTrajectorySpatialTranslate hT d U
  have hVfix : IsFixedPt
      (wholeLineCauchyBUCMildMap p hM hT (wholeLineBUCTranslate d u₀)) V := by
    change wholeLineCauchyBUCMildMap p hM hT
        (wholeLineBUCTranslate d u₀) V = V
    rw [show wholeLineCauchyBUCMildMap p hM hT
        (wholeLineBUCTranslate d u₀) V =
          wholeLineBUCTrajectorySpatialTranslate hT d
            (wholeLineCauchyBUCMildMap p hM hT u₀ U) by
      simpa only [U, V] using
        wholeLineCauchyBUCMildMap_spatialTranslate p hM hT u₀ U]
    rw [show wholeLineCauchyBUCMildMap p hM hT u₀ U = U by
      exact wholeLineCauchyBUCMildFixedPoint_isFixedPt
        p hM hT u₀ hsmall]
  have hcanon := wholeLineCauchyBUCMildFixedPoint_isFixedPt
    p hM hT (wholeLineBUCTranslate d u₀) hsmall
  exact (wholeLineCauchyBUCMildMap_contracting p hM hT
    (wholeLineBUCTranslate d u₀) hsmall).fixedPoint_unique'
      hcanon hVfix
/-- The preferred translated segment is exactly the spatial translate of the
untranslated preferred segment. -/
theorem wholeLineCauchyGlobalPreferredTranslatedSegment_eq
    (p : CMParams) (u₀ : WholeLineBUC) (c t : ℝ) :
    wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t =
      wholeLineBUCTrajectorySpatialTranslate
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalPreferredSpatialShift p u₀ c t)
        (wholeLineCauchyGlobalSegment p u₀
          (wholeLineCauchyGlobalIndex p u₀ t)) := by
  simpa only [wholeLineCauchyGlobalPreferredTranslatedSegment,
    wholeLineCauchyGlobalPreferredTranslatedDatum,
    wholeLineCauchyGlobalSegment] using
    wholeLineCauchyBUCMildFixedPoint_spatialTranslate p
      (wholeLineCauchyGlobalClamp_pos p u₀).le
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
      (wholeLineCauchyGlobalDatum p u₀
        (wholeLineCauchyGlobalIndex p u₀ t))
      (wholeLineCauchyGlobalSegmentTime_rate p u₀)
/-- At a positive global time, the global moving-frame slice equals the
moving-frame slice of the phase-normalized preferred translated segment at
its local time. -/
theorem wholeLineCauchyGlobal_coMoving_eq_preferredTranslatedSegment
    (p : CMParams) (u₀ : WholeLineBUC) {c t : ℝ} (ht : 0 < t) :
    coMovingPath c (wholeLineCauchyGlobalU p u₀) t =
      coMovingPath c
        (fun s x =>
          (wholeLineBUCTrajectoryExtend
            (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
            (wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t) s).1 x)
        (wholeLineCauchyGlobalLocalTime p u₀ t) := by
  funext x
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let d := wholeLineCauchyGlobalPreferredSpatialShift p u₀ c t
  have hq : q ∈ Set.Icc (0 : ℝ)
      (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨(wholeLineCauchyGlobalLocalTime_pos p u₀ ht).le,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht.le).le⟩
  have hext := wholeLineBUCTrajectoryExtend_eq
    (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
    (wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t) hq
  have hglobal := congrFun
    (wholeLineCauchyGlobal_coMoving_eq_fixedPointCoMoving_localTime
      p u₀ (c := c) ht) x
  have hglobal' : wholeLineCauchyGlobalU p u₀ t (x + c * t) =
      (wholeLineCauchyGlobalSegment p u₀
        (wholeLineCauchyGlobalIndex p u₀ t) ⟨q, hq⟩).1
        (x + d + c * q) := by
    calc
      wholeLineCauchyGlobalU p u₀ t (x + c * t) =
          wholeLineCauchyBUCMildFixedPointCoMovingPath p
            (wholeLineCauchyGlobalClamp_pos p u₀).le
            (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
            (wholeLineCauchyGlobalDatum p u₀
              (wholeLineCauchyGlobalIndex p u₀ t))
            (wholeLineCauchyGlobalSegmentTime_rate p u₀) c q (x + d) := by
        exact hglobal
      _ = (wholeLineCauchyGlobalSegment p u₀
            (wholeLineCauchyGlobalIndex p u₀ t) ⟨q, hq⟩).1
            (x + d + c * q) := by
        rw [wholeLineCauchyBUCMildFixedPointCoMovingPath_of_mem
          p (wholeLineCauchyGlobalClamp_pos p u₀).le
            (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
            (wholeLineCauchyGlobalDatum p u₀
              (wholeLineCauchyGlobalIndex p u₀ t))
            (wholeLineCauchyGlobalSegmentTime_rate p u₀) c q (x + d) hq]
        rfl
  unfold coMovingPath at hglobal ⊢
  change wholeLineCauchyGlobalU p u₀ t (x + c * t) =
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
      (wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t) q).1
        (x + c * q)
  rw [hext]
  rw [wholeLineCauchyGlobalPreferredTranslatedSegment_eq]
  simp only [wholeLineBUCTrajectorySpatialTranslate_apply]
  rw [hglobal']
  congr 1
  dsimp only [d]
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem wholeLineCauchyGlobalTranslatedDatumIndex_zero
    (p : CMParams) (u₀ : WholeLineBUC) (c : ℝ) :
    wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c 0 = u₀ := by
  ext x
  simp [wholeLineCauchyGlobalTranslatedDatumIndex,
    wholeLineCauchyGlobalDatum]
/-- The translated successor datum is the preceding translated canonical
segment at the half-step, observed in the moving coordinate. -/
theorem wholeLineCauchyGlobalTranslatedDatumIndex_succ_apply
    (p : CMParams) (u₀ : WholeLineBUC) (c : ℝ) (n : ℕ) (x : ℝ) :
    (wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c (n + 1)).1 x =
      (wholeLineCauchyBUCMildFixedPoint p
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        ⟨wholeLineCauchyGlobalStep p u₀,
          (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            rw [wholeLineCauchyGlobalSegmentTime_eq_two_step]
            linarith [wholeLineCauchyGlobalStep_pos p u₀]⟩).1
        (x + c * wholeLineCauchyGlobalStep p u₀) := by
  let H := wholeLineCauchyGlobalSegmentTime p u₀
  let delta := wholeLineCauchyGlobalStep p u₀
  let zdelta : Set.Icc (0 : ℝ) H :=
    ⟨delta, (wholeLineCauchyGlobalStep_pos p u₀).le,
      by
        dsimp only [H, delta]
        rw [wholeLineCauchyGlobalSegmentTime_eq_two_step]
        linarith [wholeLineCauchyGlobalStep_pos p u₀]⟩
  simp only [wholeLineCauchyGlobalTranslatedDatumIndex,
    wholeLineCauchyGlobalDatum, wholeLineBUCTranslate_apply,
    Nat.cast_add, Nat.cast_one]
  rw [wholeLineCauchyBUCMildFixedPoint_spatialTranslate]
  simp only [wholeLineBUCTrajectorySpatialTranslate_apply]
  congr 1
  ring
/-- Integrability of the exact-weight initial perturbation is sufficient for
finite-horizon H0 propagation; the scalar initial radius is constructed from
the integral itself. -/
theorem coMoving_mildFixedPoint_difference_fullWeightedL2_integrable_finiteHorizon
    (p : CMParams) {M T eta c : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 < eta)
    (heta_one : eta < 1)
    (u₀₂ u₀₁ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀₁) W)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2)) :
    ∀ z : Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1)| ^ 2) := by
  let I : ℝ := ∫ y : ℝ, Real.exp (2 * eta * y) *
    |u₀₂.1 y - u₀₁.1 y| ^ 2
  let B₀ : ℝ := Real.sqrt I
  have hI : 0 ≤ I := by
    dsimp only [I]
    exact integral_nonneg fun y =>
      mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hB₀ : 0 ≤ B₀ := Real.sqrt_nonneg _
  have henergy : (∫ y : ℝ, Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2 := by
    change I ≤ (Real.sqrt I) ^ 2
    rw [sq_sqrt hI]
  obtain ⟨B, hB, hprop⟩ :=
    exists_bound_coMoving_mildFixedPoint_difference_fullWeightedL2_finiteHorizon
      p hM hT heta heta_one hB₀ u₀₂ u₀₁ W hfixed hsmall
        hdata_full henergy
  exact fun z => (hprop z).1
/-- Exact-weight H0 propagation along every canonical half-step, relative to
any phase-normalized fixed reference trajectory. -/
theorem wholeLineCauchyGlobalTranslatedDatumIndex_fullWeightedL2_integrable
    (p : CMParams) (u₀ : WholeLineBUC) {eta c : ℝ}
    (heta : 0 < eta) (heta_one : eta < 1)
    (uWave : WholeLineBUC)
    (W : WholeLineBUCTrajectory (wholeLineCauchyGlobalSegmentTime p u₀))
    (hfixed : IsFixedPt
      (wholeLineCauchyBUCMildMap p
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le uWave) W)
    {Uw : ℝ → ℝ}
    (huWave : ∀ x, uWave.1 x = Uw x)
    (hW : ∀ z x, (W z).1 (x + c * z.1) = Uw x)
    (hinitial : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |u₀.1 x - Uw x| ^ 2)) :
    ∀ n : ℕ, Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |(wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n).1 x -
        Uw x| ^ 2) := by
  intro n
  induction n with
  | zero =>
      simpa only [wholeLineCauchyGlobalTranslatedDatumIndex_zero] using hinitial
  | succ n ih =>
      let H := wholeLineCauchyGlobalSegmentTime p u₀
      let delta := wholeLineCauchyGlobalStep p u₀
      let zdelta : Set.Icc (0 : ℝ) H :=
        ⟨delta, (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            dsimp only [H, delta]
            rw [wholeLineCauchyGlobalSegmentTime_eq_two_step]
            linarith [wholeLineCauchyGlobalStep_pos p u₀]⟩
      have hdata : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
          |(wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n).1 x -
            uWave.1 x| ^ 2) := by
        refine ih.congr (ae_of_all _ fun x => ?_)
        simp only [huWave x]
      have hnext :=
        coMoving_mildFixedPoint_difference_fullWeightedL2_integrable_finiteHorizon
          p (c := c) (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
          heta heta_one
          (wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n) uWave W
          hfixed (wholeLineCauchyGlobalSegmentTime_rate p u₀) hdata zdelta
      refine hnext.congr (ae_of_all _ fun x => ?_)
      dsimp only [zdelta, delta, H]
      rw [wholeLineCauchyGlobalTranslatedDatumIndex_succ_apply]
      rw [hW]
/-- Traveling-wave specialization of the canonical restart induction.  All
analytic assumptions below are unweighted stationary-wave facts used only to
realize the reference as a fixed point of the same clamped mild map. -/
theorem wholeLineCauchyGlobalTranslatedDatumIndex_fullWeightedL2_integrable_wave
    (p : CMParams) (u₀ : WholeLineBUC) {eta c D E Kflux FD B : ℝ}
    (heta : 0 < eta) (heta_one : eta < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ wholeLineCauchyGlobalClamp p u₀)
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
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hinitial : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |u₀.1 x - Uw x| ^ 2)) :
    ∀ n : ℕ, Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |(wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n).1 x -
        Uw x| ^ 2) := by
  let M := wholeLineCauchyGlobalClamp p u₀
  let H := wholeLineCauchyGlobalSegmentTime p u₀
  have hM1 : 1 ≤ M :=
    (MChi_ge_one_of_travelingWave hTW hbound).trans hMChi
  have hM : 0 ≤ M := zero_le_one.trans hM1
  let hUunif : UniformContinuous Uw :=
    travelingWave_U_uniformContinuous hTW hreg.U_cont
  let hUM : ∀ x, |Uw x| ≤ M := fun x => by
    rw [abs_of_pos (hTW.U_pos x)]
    exact (hbound.le_MChi x).trans hMChi
  let uWave : WholeLineBUC :=
    wholeLineTranslatedProfileBUC Uw hUunif M hUM c 0
  let W : WholeLineBUCTrajectory H :=
    wholeLineTranslatedProfileTrajectoryFrom
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
      Uw hUunif M hUM c 0
  have hfixed : IsFixedPt
      (wholeLineCauchyBUCMildMap p hM
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le uWave) W := by
    simpa only [M, H, hUunif, hUM, uWave, W] using
      (IsTravelingWave.translatedProfileTrajectoryFrom_isFixedPt
        p hTW hbound hreg
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le hMChi
        hD hFD hB hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont
        hreact hreact_cont hgrad_int (a := 0))
  have huWave : ∀ x, uWave.1 x = Uw x := by
    intro x
    simp only [uWave, wholeLineTranslatedProfileBUC_apply, mul_zero, sub_zero]
  have hW : ∀ z x, (W z).1 (x + c * z.1) = Uw x := by
    intro z x
    simp only [W, wholeLineTranslatedProfileTrajectoryFrom_apply,
      zero_add]
    congr 1
    ring
  exact wholeLineCauchyGlobalTranslatedDatumIndex_fullWeightedL2_integrable
    p u₀ heta heta_one uWave W hfixed huWave hW hinitial
/-- The preferred translated datum used by the positive-time global chart is
exactly the indexed phase-normalized datum, so the preceding induction closes
the former global `hWx2` H0 leaf. -/
theorem wholeLineCauchyGlobalPreferredTranslatedDatum_fullWeightedL2_integrable_wave
    (p : CMParams) (u₀ : WholeLineBUC) {eta c t D E Kflux FD B : ℝ}
    (heta : 0 < eta) (heta_one : eta < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ wholeLineCauchyGlobalClamp p u₀)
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
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hinitial : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |u₀.1 x - Uw x| ^ 2)) :
    Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |(wholeLineCauchyGlobalPreferredTranslatedDatum p u₀ c t).1 x -
        Uw x| ^ 2) := by
  simpa only [wholeLineCauchyGlobalPreferredTranslatedDatum,
    wholeLineCauchyGlobalPreferredSpatialShift,
    wholeLineCauchyGlobalTranslatedDatumIndex] using
    (wholeLineCauchyGlobalTranslatedDatumIndex_fullWeightedL2_integrable_wave
      p u₀ heta heta_one hTW hbound hreg hMChi hD hFD hB
      hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont hreact
      hreact_cont hgrad_int hinitial (wholeLineCauchyGlobalIndex p u₀ t))
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem
    wholeLineCauchyGlobal_fullWeightedL2_integrable_wave_chi_pos_of_initialCloseness
    (p : CMParams) (hstable : StableWaveParameterRegime p) (hchi_pos : 0 < p.χ)
    (u₀ : WholeLineBUC)
    {eta c t D E Kflux FD B : ℝ}
    (ht : 0 < t) (heta : 0 < eta) (heta_one : eta < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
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
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hclose : WeightedL2InitialCloseness eta u₀.1 Uw) :
    Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |coMovingPath c (wholeLineCauchyGlobalU p u₀) t x - Uw x| ^ 2) := by
  let M := wholeLineCauchyGlobalClamp p u₀
  let H := wholeLineCauchyGlobalSegmentTime p u₀
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let datum := wholeLineCauchyGlobalPreferredTranslatedDatum p u₀ c t
  let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj s).1 x
  have hregime : WholeLineCauchyCeilingRegime p :=
    hstable.toWholeLineCauchyCeilingRegime
  have hMChi : MChi p ≤ M := by
    have hbranch := hstable.positive_branch_of_chi_nonneg hchi_pos.le
    have hparam : wholeLineCauchyParameterCeiling p = MChi p := by
      unfold wholeLineCauchyParameterCeiling
      rw [if_neg (not_lt.mpr (le_of_eq hbranch.2))]
    have hle : MChi p ≤ wholeLineCauchyStableCeiling p u₀ := by
      rw [← hparam]
      exact le_max_right _ _
    unfold M wholeLineCauchyGlobalClamp
    linarith
  have hH : 0 ≤ H := by
    simpa only [H] using (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
  have hq : q ∈ Set.Icc (0 : ℝ) H := by
    constructor
    · simpa only [q] using (wholeLineCauchyGlobalLocalTime_pos p u₀ ht).le
    · exact (show q < H from by
        simpa only [q, H] using
          wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht.le).le
  have hdata : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |datum.1 x - Uw x| ^ 2) := by
    simpa only [datum] using
      wholeLineCauchyGlobalPreferredTranslatedDatum_fullWeightedL2_integrable_wave
        p u₀ (t := t) heta heta_one hTW hbound hreg hMChi hD hFD hB
        hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont hreact
        hreact_cont hgrad_int
        (by simpa only [WeightedL2InitialCloseness] using hclose)
  let I : ℝ := ∫ x : ℝ, Real.exp (2 * eta * x) *
    |datum.1 x - Uw x| ^ 2
  let B₀ : ℝ := Real.sqrt I
  have hI : 0 ≤ I := by
    dsimp only [I]
    exact integral_nonneg fun x =>
      mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hB₀ : 0 ≤ B₀ := Real.sqrt_nonneg _
  have henergy : (∫ x : ℝ, Real.exp (2 * eta * x) *
      |datum.1 x - Uw x| ^ 2) ≤ B₀ ^ 2 := by
    change I ≤ (Real.sqrt I) ^ 2
    rw [Real.sq_sqrt hI]
  obtain ⟨F, hF, hfull⟩ :=
    exists_uniform_fullWeighted_mildFixedPoint_wave_value_hypotheses_finiteHorizon
      (M := M) (T := H) (eta := eta) (c := c) (B₀ := B₀)
      (D := D) (E := E) (Kflux := Kflux) (FD := FD) (B := B)
      p hH heta heta_one hB₀ datum
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        hTW hbound hreg hMChi hD hFD hB hUd hUdd hUddcont hflux
        hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int
        hdata henergy
  have hlocal : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |coMovingPath c u q x - Uw x| ^ 2) := by
    exact (hfull q hq).1
  have hco : coMovingPath c (wholeLineCauchyGlobalU p u₀) t =
      coMovingPath c u q := by
    simpa only [u, Traj, q] using
      wholeLineCauchyGlobal_coMoving_eq_preferredTranslatedSegment
        p u₀ (c := c) ht
  simpa only [hco] using hlocal
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Near a positive global time, the moving-frame global orbit is the
phase-normalized preferred segment with its local time shifted by the segment
base time. -/
theorem wholeLineCauchyGlobal_coMoving_eventuallyEq_preferredTranslated
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {c t : ℝ} (ht : 0 < t) :
    let a := (wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
      wholeLineCauchyGlobalStep p u₀
    let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
    let u : ℝ → ℝ → ℝ := fun q x =>
      (wholeLineBUCTrajectoryExtend
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj q).1 x
    (fun s => coMovingPath c (wholeLineCauchyGlobalU p u₀) s)
      =ᶠ[nhds t] fun s => coMovingPath c u (s - a) := by
  dsimp only
  let a := (wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
    wholeLineCauchyGlobalStep p u₀
  let d := wholeLineCauchyGlobalPreferredSpatialShift p u₀ c t
  let Base := wholeLineCauchyGlobalSegment p u₀
    (wholeLineCauchyGlobalIndex p u₀ t)
  let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
  let u : ℝ → ℝ → ℝ := fun q x =>
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj q).1 x
  filter_upwards [wholeLineCauchyGlobalBUC_eventuallyEq_preferred
      p hregime u₀ hu₀ ht] with s hs
  funext x
  have hsx := congrArg (fun w : WholeLineBUC => w.1 (x + c * s)) hs
  change wholeLineCauchyGlobalU p u₀ s (x + c * s) =
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj (s - a)).1
      (x + c * (s - a))
  rw [show Traj = wholeLineBUCTrajectorySpatialTranslate
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le d Base by
    simpa only [Traj, d, Base] using
      wholeLineCauchyGlobalPreferredTranslatedSegment_eq p u₀ c t]
  rw [wholeLineBUCTrajectoryExtend_spatialTranslate]
  simp only [wholeLineBUCTranslate_apply]
  have hd : d = c * a := by
    simp only [d, a, wholeLineCauchyGlobalPreferredSpatialShift]
  rw [hd, show x + c * (s - a) + c * a = x + c * s by ring]
  simpa only [wholeLineCauchyGlobalU, Base, a] using hsx
/-- Scalar weighted energies agree on the same preferred global chart. -/
theorem wholeLineCauchyGlobal_weightedEnergy_eventuallyEq_preferredTranslated
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {eta c t : ℝ} {U : ℝ → ℝ} (ht : 0 < t) :
    let a := (wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
      wholeLineCauchyGlobalStep p u₀
    let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
    let u : ℝ → ℝ → ℝ := fun q x =>
      (wholeLineBUCTrajectoryExtend
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj q).1 x
    (weightedEnergy eta c (wholeLineCauchyGlobalU p u₀) U)
      =ᶠ[nhds t] fun s => weightedEnergy eta c u U (s - a) := by
  dsimp only
  let a := (wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
    wholeLineCauchyGlobalStep p u₀
  let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
  let u : ℝ → ℝ → ℝ := fun q x =>
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj q).1 x
  have hco := wholeLineCauchyGlobal_coMoving_eventuallyEq_preferredTranslated
    p hregime u₀ hu₀ (c := c) ht
  dsimp only at hco
  filter_upwards [hco] with s hs
  unfold weightedEnergy weightedHalfEnergy
    Chemotaxis.Paper1.wholeLineHalfEnergy weightedPopulation
  rw [hs]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The natural regularity capstone makes the full local weighted energy
differentiable at every strictly positive interior time. -/
theorem
    wholeLineCauchyBUCMildFixedPoint_weightedEnergy_differentiableAt_natural
    (p : CMParams)
    {M T t Blog eta c D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht0 : 0 < t) (htT : t < T)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta)
    (heta_one : eta < 1) (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {U V : ℝ → ℝ}
    (hchi : p.χ ≠ 0)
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
    DifferentiableAt ℝ (weightedEnergy eta c u U) t := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  obtain ⟨_hu2, hhalf, _hdiff, _hWx2⟩ :=
    wholeLineCauchyBUCMildFixedPoint_weightedEnergy_regularHypotheses_natural
      p hM hT ht0 htT hBlog heta heta_one hetaCap u₀ hsmall hstrip
        hchi hc hTW hbound hreg hMChi hlog hD hFD hB hUd hUdd hUddcont
        hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int
        hdata_full
  have henergy : HasDerivAt (weightedEnergy eta c u U)
      (2 * ∫ x : ℝ,
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationT eta
            (coMovingMaterialTime c u) t x) t := by
    exact hhalf.const_mul 2
  exact henergy.differentiableAt
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem
    wholeLineCauchyGlobal_eventually_weightedEnergy_deriv_le_negative_chi_pos_natural
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi_pos : 0 < p.χ)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {Blog eta c D E Kflux FD B : ℝ}
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta) (heta_one : eta < 1)
    {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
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
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    ∃ M : ℝ, MChi p < M ∧
      weightQuadratic c (weightCommonA p M)
          (weightCommonB p M) eta < 0 ∧
      ∀ᶠ t in atTop, 0 < t ∧
        deriv (weightedEnergy eta c
          (wholeLineCauchyGlobalU p u₀) U) t ≤
          2 * weightQuadratic c (weightCommonA p M)
              (weightCommonB p M) eta *
            weightedEnergy eta c
              (wholeLineCauchyGlobalU p u₀) U t := by
  obtain ⟨M, hM, hquadratic⟩ :=
    exists_common_bound_gt_MChi_of_weight_window
      p hregime hc hroot hetaCap
  have hbranch := hregime.positive_branch_of_chi_nonneg hchi_pos.le
  have hχ_lt : p.χ < 1 :=
    lt_of_lt_of_le hbranch.1 (chiStar_le_one p)
  have htail :=
    wholeLineCauchyGlobal_uniformLimsupLe_MChi_of_chi_pos
      p hchi_pos hχ_lt hbranch.2
      hregime.toWholeLineCauchyCeilingRegime u₀ hu₀
      (M - MChi p) (by linarith)
  refine ⟨M, hM, hquadratic, ?_⟩
  filter_upwards [htail, eventually_gt_atTop (0 : ℝ)] with t ht htp
  refine ⟨htp, ?_⟩
  apply
    wholeLineCauchyGlobal_weightedEnergy_deriv_le_common_of_target_bound_chi_pos_natural
      p hregime hchi_pos u₀ hu₀ htp hM.le
  · intro x
    have hx := ht x
    linarith
  · exact hBlog
  · exact heta
  · exact heta_one
  · exact hetaCap
  · exact hc
  · exact hTW
  · exact hbound
  · exact hreg
  · exact hlog
  · exact hD
  · exact hFD
  · exact hB
  · exact hUd
  · exact hUdd
  · exact hUddcont
  · exact hflux
  · exact hfluxd
  · exact hflux_has
  · exact hfluxd_cont
  · exact hreact
  · exact hreact_cont
  · exact hgrad_int
  · exact hinitial
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyGlobal_weightedEnergy_differentiableAt_positive_chi_pos_natural
    (p : CMParams) (hstable : StableWaveParameterRegime p) (hchi_pos : 0 < p.χ)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {Blog eta c t D E Kflux FD B : ℝ}
    (ht : 0 < t) (hBlog : 0 ≤ Blog)
    (heta : 0 < eta) (heta_one : eta < 1)
    (hetaCap : eta < stabilityWeightCap p)
    {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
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
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    DifferentiableAt ℝ (weightedEnergy eta c
      (wholeLineCauchyGlobalU p u₀) U) t := by
  let M₀ := wholeLineCauchyGlobalClamp p u₀
  let H := wholeLineCauchyGlobalSegmentTime p u₀
  let a := (wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
    wholeLineCauchyGlobalStep p u₀
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let d := wholeLineCauchyGlobalPreferredSpatialShift p u₀ c t
  let Base := wholeLineCauchyGlobalSegment p u₀
    (wholeLineCauchyGlobalIndex p u₀ t)
  let datum := wholeLineCauchyGlobalPreferredTranslatedDatum p u₀ c t
  let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj s).1 x
  have hregime : WholeLineCauchyCeilingRegime p :=
    hstable.toWholeLineCauchyCeilingRegime
  have hM₀ : 0 ≤ M₀ := (wholeLineCauchyGlobalClamp_pos p u₀).le
  have hH : 0 ≤ H := (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
  have hq0 : 0 < q := by
    simpa only [q] using wholeLineCauchyGlobalLocalTime_pos p u₀ ht
  have hqH : q < H := by
    simpa only [q, H] using
      wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht.le
  have hMChi₀ : MChi p ≤ M₀ := by
    have hbranch := hstable.positive_branch_of_chi_nonneg hchi_pos.le
    have hparam : wholeLineCauchyParameterCeiling p = MChi p := by
      unfold wholeLineCauchyParameterCeiling
      rw [if_neg (not_lt.mpr (le_of_eq hbranch.2))]
    have hle : MChi p ≤ wholeLineCauchyStableCeiling p u₀ := by
      rw [← hparam]
      exact le_max_right _ _
    unfold M₀ wholeLineCauchyGlobalClamp
    linarith
  have hstrip : ∀ z : Set.Icc (0 : ℝ) H, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM₀ hH datum
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) z).1 x ∈
          Set.Icc (0 : ℝ) M₀ := by
    intro z x
    have hbase :=
      (wholeLineCauchyGlobalDatum_segment_bounds p hregime u₀ hu₀
        (wholeLineCauchyGlobalIndex p u₀ t)).2.1 z (x + d)
    change (Traj z).1 x ∈ Set.Icc (0 : ℝ) M₀
    rw [show Traj = wholeLineBUCTrajectorySpatialTranslate hH d Base by
      simpa only [Traj, d, Base, hH] using
        wholeLineCauchyGlobalPreferredTranslatedSegment_eq p u₀ c t]
    simpa only [wholeLineBUCTrajectorySpatialTranslate_apply,
      M₀, H, d, Base] using hbase
  have hdata : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |datum.1 x - U x| ^ 2) := by
    simpa only [datum] using
      wholeLineCauchyGlobalPreferredTranslatedDatum_fullWeightedL2_integrable_wave
        p u₀ (t := t) heta heta_one hTW hbound hreg hMChi₀ hD hFD hB
        hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont hreact
        hreact_cont hgrad_int
        (by simpa only [WeightedL2InitialCloseness] using hinitial)
  have hlocal : DifferentiableAt ℝ
      (weightedEnergy eta c u U) q := by
    exact (wholeLineCauchyBUCMildFixedPoint_weightedEnergy_differentiableAt_natural
              p hM₀ hH hq0 hqH hBlog heta heta_one hetaCap datum
                (wholeLineCauchyGlobalSegmentTime_rate p u₀) hstrip
                (ne_of_gt hchi_pos) hc hTW hbound hreg hMChi₀ hlog hD hFD hB
                hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont hreact
                hreact_cont hgrad_int hdata)
  have hshift : DifferentiableAt ℝ
      (fun s => weightedEnergy eta c u U (s - a)) t := by
    have hcomp := hlocal.comp t (differentiableAt_id.sub_const a)
    exact hcomp
  have henergy :=
    wholeLineCauchyGlobal_weightedEnergy_eventuallyEq_preferredTranslated
      p hregime u₀ hu₀ (eta := eta) (c := c) (U := U) ht
  dsimp only at henergy
  exact henergy.differentiableAt_iff.mpr hshift
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyGlobal_coMovingWeightedL2Convergence_chi_pos_natural
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi_pos : 0 < p.χ)
    {c eta : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) U := by
  have hs : WaveStaticNaturalData p c U V :=
    waveStaticNaturalData_of_wave p (ne_of_gt hchi_pos) hc hTW hbound hreg
  have heta : 0 < eta :=
    ((weightConcreteStabilityBudget p hregime).rootMinus_pos hc).trans hroot
  have heta_one : eta < 1 := by
    have hcap_one : stabilityWeightCap p ≤ 1 := by
      unfold stabilityWeightCap
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    exact hetaCap.trans_le hcap_one
  obtain ⟨M, _hM, hquadratic, htail⟩ :=
    wholeLineCauchyGlobal_eventually_weightedEnergy_deriv_le_negative_chi_pos_natural
      (Blog := 1) (D := concreteLu p)
      (E := waveSecondDerivativeBound p c)
      (Kflux := waveFluxBound p)
      (FD := waveFluxDerivativeBound p)
      (B := waveShiftedReactionBound p)
      p hregime hchi_pos u₀ hu₀ hroot hetaCap hs.hBlog heta heta_one
        hc hTW hbound hreg hs.hlog hs.hD hs.hFD hs.hB hs.hUd hs.hUdd
        hs.hUddcont hs.hflux hs.hfluxd hs.hflux_has hs.hfluxd_cont
        hs.hreact hs.hreact_cont hs.hgrad_int hinitial
  let C : ℝ := 2 * weightQuadratic c
    (weightCommonA p M) (weightCommonB p M) eta
  have hC : C < 0 := by
    dsimp only [C]
    linarith
  have hgrowth : ∀ᶠ t in atTop,
      deriv (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U) t ≤
        C * weightedEnergy eta c
          (wholeLineCauchyGlobalU p u₀) U t := by
    filter_upwards [htail] with t ht
    simpa only [C] using ht.2
  have hdiff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ
      (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U) t := by
    intro t ht
    exact
      wholeLineCauchyGlobal_weightedEnergy_differentiableAt_positive_chi_pos_natural
        (Blog := 1) (D := concreteLu p)
        (E := waveSecondDerivativeBound p c)
        (Kflux := waveFluxBound p)
        (FD := waveFluxDerivativeBound p)
        (B := waveShiftedReactionBound p)
        p hregime hchi_pos u₀ hu₀ ht hs.hBlog heta heta_one hetaCap hc hTW hbound
          hreg hs.hlog hs.hD hs.hFD hs.hB hs.hUd hs.hUdd hs.hUddcont
          hs.hflux hs.hfluxd hs.hflux_has hs.hfluxd_cont hs.hreact
          hs.hreact_cont hs.hgrad_int hinitial
  have hcont : ContinuousOn
      (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U) (Set.Ioi (0 : ℝ)) := by
    intro t ht
    exact (hdiff t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt
      (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U)
      (deriv (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U) t) t := by
    intro t ht
    exact (hdiff t ht).hasDerivAt
  have henergy_int : ∀ᶠ t in atTop, Integrable (fun z : ℝ =>
      Real.exp (2 * eta * z) *
        |wholeLineCauchyGlobalU p u₀ t (z + c * t) - U z| ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simpa only [coMovingPath] using
      (wholeLineCauchyGlobal_fullWeightedL2_integrable_wave_chi_pos_of_initialCloseness
        (D := concreteLu p)
        (E := waveSecondDerivativeBound p c)
        (Kflux := waveFluxBound p)
        (FD := waveFluxDerivativeBound p)
        (B := waveShiftedReactionBound p)
        p hregime hchi_pos u₀ ht heta heta_one hTW hbound hreg hs.hD hs.hFD
          hs.hB hs.hUd hs.hUdd hs.hUddcont hs.hflux hs.hfluxd
          hs.hflux_has hs.hfluxd_cont hs.hreact hs.hreact_cont
          hs.hgrad_int hinitial)
  exact CoMovingWeightedL2Convergence.of_weightedEnergy_eventual_decay
    hC hcont hderiv hgrowth henergy_int
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Positive-sensitivity Step 4: once the left-equilibrium dynamics is supplied,
the canonical solution has weighted `L²` convergence AND uniform moving-frame
convergence to the wave. -/
theorem
    wholeLineCauchyGlobal_solution_weighted_and_uniformConvergence_chi_pos_of_leftEquilibrium
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_lt : p.χ < 1)
    {c eta : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft₀ : StrictlyPositiveAtLeft u₀.1)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U)
    (hleftEq : UniformCoMovingLeftEquilibriumConvergence c
      (wholeLineCauchyGlobalU p u₀)) :
    IsGlobalCauchySolutionFrom p u₀.1
        (wholeLineCauchyGlobalU p u₀) (wholeLineCauchyGlobalV p u₀) ∧
      CoMovingWeightedL2Convergence eta c (wholeLineCauchyGlobalU p u₀) U ∧
        UniformMovingFrameConvergence c (wholeLineCauchyGlobalU p u₀) U := by
  have hceiling : WholeLineCauchyCeilingRegime p := by
    rcases hregime with hneg | hpos
    · exact Or.inl hneg.1.le
    · exact Or.inr ⟨hpos.1, Or.inr ⟨hchi_lt, hpos.2.2⟩⟩
  have heta : 0 < eta :=
    ((weightConcreteStabilityBudget p hregime).rootMinus_pos hc).trans hroot
  have heta_one : eta < 1 := by
    have hcap_one : stabilityWeightCap p ≤ 1 := by
      unfold stabilityWeightCap
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    exact hetaCap.trans_le hcap_one
  have hs : WaveStaticNaturalData p c U V :=
    waveStaticNaturalData_of_wave p (ne_of_gt hchi) hc hTW hbound hreg
  -- global solution
  have hsol : IsGlobalCauchySolutionFrom p u₀.1
      (wholeLineCauchyGlobalU p u₀) (wholeLineCauchyGlobalV p u₀) :=
    wholeLineCauchyGlobal_isGlobalCauchySolutionFrom_of_posAtBot
      p hceiling u₀ hu₀ hleft₀
  -- weighted L² convergence
  have hweighted : CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) U :=
    wholeLineCauchyGlobal_coMovingWeightedL2Convergence_chi_pos_natural
      p hregime hchi hc hTW hbound hreg hroot hetaCap u₀ hu₀ hinitial
  -- eventual integrability of the moving-frame energy
  have henergyInt : EventuallyIntegrableMovingFrameEnergy eta 0
      (coMovingPath c (wholeLineCauchyGlobalU p u₀)) U := by
    unfold EventuallyIntegrableMovingFrameEnergy
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simpa [movingFrameError, coMovingPath] using
      (wholeLineCauchyGlobal_fullWeightedL2_integrable_wave_chi_pos_of_initialCloseness
        (D := concreteLu p)
        (E := waveSecondDerivativeBound p c)
        (Kflux := waveFluxBound p)
        (FD := waveFluxDerivativeBound p)
        (B := waveShiftedReactionBound p)
        p hregime hchi u₀ ht heta heta_one hTW hbound hreg hs.hD hs.hFD
          hs.hB hs.hUd hs.hUdd hs.hUddcont hs.hflux hs.hfluxd
          hs.hflux_has hs.hfluxd_cont hs.hreact hs.hreact_cont
          hs.hgrad_int hinitial)
  -- spatial modulus (χ-general)
  have hmod : EventuallyUniformMovingFrameSpatialModulus 0
      (coMovingPath c (wholeLineCauchyGlobalU p u₀)) U :=
    wholeLineCauchyGlobal_eventuallyUniformMovingFrameSpatialModulus
      p hceiling u₀ hu₀ c hTW hreg
  -- left tail from the carried left-equilibrium input (χ-general)
  have hlefttail : UniformMovingFrameLeftTailConvergence 0
      (coMovingPath c (wholeLineCauchyGlobalU p u₀)) U :=
    uniformMovingFrameLeftTailConvergence_of_leftEquilibrium
      hleftEq hTW.lim_neg_inf.1
  exact ⟨hsol, hweighted,
    uniformMovingFrameConvergence_of_coMovingWeightedL2_of_modulus_of_leftTail
      heta henergyInt hweighted hmod hlefttail⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Every time after the first late seam belongs to one of the canonical
closed windows used by the plateau induction. -/
theorem exists_canonical_closed_window_coordinates
    {delta t : ℝ} (hdelta : 0 < delta) (N : ℕ)
    (ht : ((N : ℝ) + 1) * delta ≤ t) :
    ∃ n : ℕ, N ≤ n ∧ ∃ r ∈ Set.Icc (0 : ℝ) delta,
      t = ((n : ℝ) + 1) * delta + r := by
  let k : ℕ := Nat.floor (t / delta)
  have ht0 : 0 ≤ t := by
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    exact (mul_nonneg (by linarith) hdelta.le).trans ht
  have hratio0 : 0 ≤ t / delta := div_nonneg ht0 hdelta.le
  have hklo : (k : ℝ) ≤ t / delta := by
    simpa only [k] using Nat.floor_le hratio0
  have hkhi : t / delta < (k : ℝ) + 1 := by
    simpa only [k] using Nat.lt_floor_add_one (t / delta)
  have hkNat : N + 1 ≤ k := by
    apply Nat.le_floor
    exact (le_div_iff₀ hdelta).2 (by
      simpa only [Nat.cast_add, Nat.cast_one] using ht)
  have hkpos : 0 < k :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans (Nat.succ_le_succ (Nat.zero_le N)) hkNat)
  let n : ℕ := k.pred
  have hn : N ≤ n := by
    apply Nat.le_pred_of_lt
    exact (Nat.lt_succ_self N).trans_le hkNat
  have hnk : n + 1 = k := by
    dsimp only [n]
    simpa only [Nat.succ_eq_add_one] using Nat.succ_pred_eq_of_pos hkpos
  let r : ℝ := t - (k : ℝ) * delta
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    exact sub_nonneg.mpr ((le_div_iff₀ hdelta).1 hklo)
  have hrlt : r < delta := by
    dsimp only [r]
    have := (div_lt_iff₀ hdelta).1 hkhi
    nlinarith
  refine ⟨n, hn, r, ⟨hr0, hrlt.le⟩, ?_⟩
  have hnkReal : (n : ℝ) + 1 = (k : ℝ) := by
    exact_mod_cast hnk
  rw [hnkReal]
  dsimp only [r]
  ring
/-- A windowwise lower comparison is automatically an all-real-time lower
comparison after the first late seam. -/
theorem wholeLineCauchyGlobal_ge_lowerBarrierPlateau_of_late_time
    (p : CMParams) (u₀ : WholeLineBUC)
    {N : ℕ} {c kappa kappaTilde D t : ℝ}
    (hpersist : ∀ n : ℕ, N ≤ n →
      ∀ r ∈ Set.Icc (0 : ℝ) (wholeLineCauchyGlobalStep p u₀), ∀ x,
        lowerBarrierPlateau kappa kappaTilde D x ≤
          wholeLineCauchyGlobalU p u₀
            (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
            (x + c * (((n : ℝ) + 1) *
              wholeLineCauchyGlobalStep p u₀ + r)))
    (ht : ((N : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ ≤ t) (x : ℝ) :
    lowerBarrierPlateau kappa kappaTilde D x ≤
      wholeLineCauchyGlobalU p u₀ t (x + c * t) := by
  obtain ⟨n, hn, r, hr, htime⟩ :=
    exists_canonical_closed_window_coordinates
      (wholeLineCauchyGlobalStep_pos p u₀) N ht
  rw [htime]
  exact hpersist n hn r hr x
/-- A persistent positive plateau gives a fixed positive spatial floor on a
fixed left half-line at every sufficiently late real time. -/
theorem wholeLineCauchyGlobal_eventual_coMoving_left_floor_of_persistent_plateau
    (p : CMParams) (u₀ : WholeLineBUC)
    {N : ℕ} {c kappa kappaTilde D : ℝ}
    (hkappa : 0 < kappa) (hgap : kappa < kappaTilde) (hD : 1 ≤ D)
    (hpersist : ∀ n : ℕ, N ≤ n →
      ∀ r ∈ Set.Icc (0 : ℝ) (wholeLineCauchyGlobalStep p u₀), ∀ x,
        lowerBarrierPlateau kappa kappaTilde D x ≤
          wholeLineCauchyGlobalU p u₀
            (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
            (x + c * (((n : ℝ) + 1) *
              wholeLineCauchyGlobalStep p u₀ + r))) :
    ∃ T R d : ℝ, 0 < d ∧
      ∀ t, T ≤ t → ∀ x, x ≤ R →
        d ≤ wholeLineCauchyGlobalU p u₀ t (x + c * t) := by
  let T : ℝ := ((N : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀
  let R : ℝ := lowerBarrierXPlus kappa kappaTilde D
  let d : ℝ := lowerBarrierRaw kappa kappaTilde D R
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hdpos : 0 < d := by
    simpa only [d, R] using
      lowerBarrierRaw_pos_at_xplus hkappa (sub_pos.mpr hgap) hDpos
  refine ⟨T, R, d, hdpos, ?_⟩
  intro t ht x hx
  have hlate := wholeLineCauchyGlobal_ge_lowerBarrierPlateau_of_late_time
    p u₀ hpersist (by simpa only [T] using ht) x
  rw [lowerBarrierPlateau_eq_const_of_le (by simpa only [R] using hx)] at hlate
  simpa only [d, R] using hlate
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Closed-window induction propagates one positive-sensitivity plateau over
all late canonical windows. -/
theorem
    wholeLineCauchyGlobal_ge_lowerBarrierPlateau_on_all_late_windows_chiPos
    (p : CMParams) (hceiling : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {N : ℕ} {c kappa kappaTilde D Q : ℝ}
    (hcond : PositivePaperLemma42ExactConditions
      p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q) (hQχ : p.χ * Q ^ p.γ < 1)
    (hD : paperScaledDMin p Q kappa kappaTilde c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau kappa kappaTilde D x ≤
      chiPosTrapPlateauFloor p Q)
    (htrap : ∀ n : ℕ, N ≤ n →
      InTimeWaveTrapSet kappa Q
        (wholeLineCauchyGlobalStep p u₀)
        (fun r x => wholeLineCauchyGlobalU p u₀
          (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
          (x + c * (((n : ℝ) + 1) *
            wholeLineCauchyGlobalStep p u₀ + r))))
    (hseed : ∀ x, lowerBarrierPlateau kappa kappaTilde D x ≤
      wholeLineCauchyGlobalU p u₀
        (((N : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀)
        (x + c * (((N : ℝ) + 1) *
          wholeLineCauchyGlobalStep p u₀))) :
    ∀ n : ℕ, N ≤ n →
      ∀ r ∈ Set.Icc (0 : ℝ) (wholeLineCauchyGlobalStep p u₀), ∀ x,
        lowerBarrierPlateau kappa kappaTilde D x ≤
          wholeLineCauchyGlobalU p u₀
            (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
            (x + c * (((n : ℝ) + 1) *
              wholeLineCauchyGlobalStep p u₀ + r)) := by
  let step := wholeLineCauchyGlobalStep p u₀
  have hstep : 0 < step := by
    simpa only [step] using wholeLineCauchyGlobalStep_pos p u₀
  have hind : ∀ k : ℕ,
      ∀ r ∈ Set.Icc (0 : ℝ) step, ∀ x,
        lowerBarrierPlateau kappa kappaTilde D x ≤
          wholeLineCauchyGlobalU p u₀
            ((((N + k : ℕ) : ℝ) + 1) * step + r)
            (x + c * ((((N + k : ℕ) : ℝ) + 1) * step + r)) := by
    intro k
    induction k with
    | zero =>
        have ht₀ : 0 < ((N : ℝ) + 1) * step := by
          have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
          positivity
        have hwindow :=
          wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiPos_scaled
            p hceiling u₀ hu₀ ht₀ hstep hcond hQ hQχ hD hD1 hplateau
              (by simpa only [step] using htrap N le_rfl)
              (by simpa only [step] using hseed)
        simpa only [Nat.add_zero, step] using hwindow
    | succ k ih =>
        have hNkSucc : N ≤ N + k.succ := Nat.le_add_right N k.succ
        have hseam : ∀ x, lowerBarrierPlateau kappa kappaTilde D x ≤
            wholeLineCauchyGlobalU p u₀
              ((((N + k.succ : ℕ) : ℝ) + 1) * step)
              (x + c * ((((N + k.succ : ℕ) : ℝ) + 1) * step)) := by
          intro x
          have hend := ih step ⟨hstep.le, le_rfl⟩ x
          have htime :
              ((((N + k : ℕ) : ℝ) + 1) * step + step) =
                (((((N + k.succ : ℕ) : ℝ) + 1) * step)) := by
            push_cast
            ring
          simpa only [htime] using hend
        have ht₀ : 0 < (((N + k.succ : ℕ) : ℝ) + 1) * step := by
          have hNk0 : 0 ≤ ((N + k.succ : ℕ) : ℝ) := Nat.cast_nonneg _
          positivity
        have hwindow :=
          wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiPos_scaled
            p hceiling u₀ hu₀ ht₀ hstep hcond hQ hQχ hD hD1 hplateau
              (by simpa only [step] using htrap (N + k.succ) hNkSucc)
              hseam
        simpa only [step] using hwindow
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa only [step] using hind k
/-- The canonical positive-sensitivity orbit admits one stationary positive
lower plateau on every sufficiently late closed restart window.  The same
height `Q > MChi p` is retained both in the scaled upper trap and in the
sharp condition `p.χ * Q^p.γ < 1` used by the two positive operator ledgers. -/
theorem
    wholeLineCauchyGlobal_exists_persistent_lowerBarrierPlateau_chi_pos_natural
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1)
    {c eta kappaOne : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hstrict : HasStrictWaveUpperTailBound p c U)
    (hkappaOne : kappa c < kappaOne)
    (_hkappaOne_one : kappaOne < 1)
    (htail : HasWaveRightTailAsymptotic c kappaOne U)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hu₀left : StrictlyPositiveAtLeft u₀.1)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    ∃ N : ℕ, ∃ kappaTilde D Q : ℝ,
      MChi p < Q ∧
      1 < Q ∧
      p.χ * Q ^ p.γ < 1 ∧
      kappa c < kappaTilde ∧
      kappaTilde < kappaOne ∧
      kappaTilde < eta ∧
      PositivePaperLemma42ExactConditions
        p c (kappa c) kappaTilde 1 ∧
      1 ≤ D ∧
      paperScaledDMin p Q (kappa c) kappaTilde c < D ∧
      (∀ x, lowerBarrierPlateau (kappa c) kappaTilde D x ≤
        chiPosTrapPlateauFloor p Q) ∧
      (∀ n : ℕ, N ≤ n →
        InTimeWaveTrapSet (kappa c) Q
          (wholeLineCauchyGlobalStep p u₀)
          (fun r x => wholeLineCauchyGlobalU p u₀
            (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
            (x + c * (((n : ℝ) + 1) *
              wholeLineCauchyGlobalStep p u₀ + r)))) ∧
      ∀ n : ℕ, N ≤ n →
        ∀ r ∈ Set.Icc (0 : ℝ) (wholeLineCauchyGlobalStep p u₀), ∀ x,
          lowerBarrierPlateau (kappa c) kappaTilde D x ≤
            wholeLineCauchyGlobalU p u₀
              (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
              (x + c * (((n : ℝ) + 1) *
                wholeLineCauchyGlobalStep p u₀ + r)) := by
  have hbaseline : stabilitySpeedBaseline p ≤
      correctedCStarStar p p.χ :=
    correctedCStarStar_baseline_le p
  have hc_two : 2 < c :=
    two_lt_of_stabilitySpeedBaseline_lt hbaseline hc
  have hkappa : 0 < kappa c := kappa_pos_of_two_lt hc_two
  have hkappa_one : kappa c < 1 := kappa_lt_one_of_two_lt hc_two
  have hkappa_eta : kappa c < eta :=
    ((weightConcreteStabilityBudget p hregime).kappa_le_rootMinus hc).trans_lt
      hroot
  have heta : 0 < eta := hkappa.trans hkappa_eta
  have heta_one : eta < 1 := by
    have hcap_one : stabilityWeightCap p ≤ 1 := by
      unfold stabilityWeightCap
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_right
        (Real.rpow_nonneg (abs_nonneg _) _)
    exact hetaCap.trans_le hcap_one
  have hbound : HasWaveUpperTailBound p c U :=
    hstrict.hasWaveUpperTailBound
  obtain ⟨r, hr, hMChiQraw, hQoneraw, hQtrapraw, N, htrapraw⟩ :=
    wholeLineCauchyGlobal_exists_chiPos_plateau_window
      p hregime hchi hchi_half hcritical hc hTW hreg hbound hroot
        hetaCap u₀ hu₀ hinitial
  let Q : ℝ := MChi p + r
  have hMChiQ : MChi p < Q := by
    simpa only [Q] using hMChiQraw
  have hQone : 1 < Q := by
    simpa only [Q] using hQoneraw
  have hQ : 1 ≤ Q := hQone.le
  have hQtrap : p.χ * Q ^ p.γ < 1 := by
    simpa only [Q] using hQtrapraw
  have htrap : ∀ n : ℕ, N ≤ n →
      InTimeWaveTrapSet (kappa c) Q
        (wholeLineCauchyGlobalStep p u₀)
        (fun s x => wholeLineCauchyGlobalU p u₀
          (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + s)
          (x + c * (((n : ℝ) + 1) *
            wholeLineCauchyGlobalStep p u₀ + s))) := by
    simpa only [Q] using htrapraw
  let cap : ℝ := min ((1 + p.α) * kappa c)
    (min (p.m * kappa c + 1 / 2) 1)
  have hkappa_cap : kappa c < cap := by
    dsimp only [cap]
    apply lt_min
    · nlinarith [p.hα]
    · apply lt_min
      · nlinarith [p.hm, hkappa]
      · exact hkappa_one
  have hcapRange :
      cap ≤ min ((1 + p.α) * kappa c)
        (min (p.m * kappa c + 1 / 2) 1) := le_rfl
  let step := wholeLineCauchyGlobalStep p u₀
  have hstep : 0 < step := by
    simpa only [step] using wholeLineCauchyGlobalStep_pos p u₀
  let t₀ : ℝ := ((N : ℝ) + 1) * step
  have ht₀ : 0 < t₀ := by
    dsimp only [t₀]
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    positivity
  obtain ⟨kappaTilde, D, hkappaTilde, hkappaTildeOne,
      hkappaTildeEta, _hkappaTildeCap, _hkappaTildeTwo,
      hcond, hD1, hDscaled, hplateau, hseed⟩ :=
    wholeLineCauchyGlobal_exists_compatible_lowerBarrierPlateau_seed_at_time_chi_pos
      p hregime hchi hchi_half hcritical
      (fun kappaTilde =>
        paperScaledDMin p Q (kappa c) kappaTilde c)
      hc hQ hQtrap hkappaOne hkappa_eta heta_one hkappa_cap hcapRange
        ht₀ hTW hbound hreg htail u₀ hu₀ hu₀left hinitial
  have hseed' : ∀ x,
      lowerBarrierPlateau (kappa c) kappaTilde D x ≤
        wholeLineCauchyGlobalU p u₀
          (((N : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀)
          (x + c * (((N : ℝ) + 1) *
            wholeLineCauchyGlobalStep p u₀)) := by
    simpa only [coMovingPath, t₀, step] using hseed
  have hpersist :=
    wholeLineCauchyGlobal_ge_lowerBarrierPlateau_on_all_late_windows_chiPos
      p hregime.toWholeLineCauchyCeilingRegime u₀ hu₀ hcond hQ hQtrap
        hDscaled hD1 hplateau htrap hseed'
  exact ⟨N, kappaTilde, D, Q, hMChiQ, hQone, hQtrap,
    hkappaTilde, hkappaTildeOne, hkappaTildeEta, hcond, hD1,
    hDscaled, hplateau, htrap, hpersist⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Uniform moving-frame limits of one orbit are unique. -/
theorem UniformMovingFrameConvergence.profile_eq_of_common_orbit
    {c : ℝ} {u : ℝ → ℝ → ℝ} {U₁ U₂ : ℝ → ℝ}
    (h₁ : UniformMovingFrameConvergence c u U₁)
    (h₂ : UniformMovingFrameConvergence c u U₂) :
    ∀ x, U₁ x = U₂ x := by
  intro y
  by_contra hne
  have hdist_pos : 0 < |U₁ y - U₂ y| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases h₁ (|U₁ y - U₂ y| / 3) (by positivity) with ⟨T₁, hT₁⟩
  rcases h₂ (|U₁ y - U₂ y| / 3) (by positivity) with ⟨T₂, hT₂⟩
  let t : ℝ := max T₁ T₂
  let x : ℝ := y + c * t
  have hframe : x - c * t = y := by
    dsimp [x]
    ring
  have h₁lt : |u t x - U₁ y| < |U₁ y - U₂ y| / 3 := by
    simpa [hframe] using hT₁ t x (by simp [t])
  have h₂lt : |u t x - U₂ y| < |U₁ y - U₂ y| / 3 := by
    simpa [hframe] using hT₂ t x (by simp [t])
  have htri :
      |U₁ y - U₂ y| ≤ |U₁ y - u t x| + |u t x - U₂ y| :=
    abs_sub_le (U₁ y) (u t x) (U₂ y)
  have hsum :
      |U₁ y - u t x| + |u t x - U₂ y| <
        |U₁ y - U₂ y| / 3 + |U₁ y - U₂ y| / 3 :=
    add_lt_add (by simpa [abs_sub_comm] using h₁lt) h₂lt
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The scalar gap contracts exactly as in the whole-line case, under the
paper's full exponent hypothesis `m + γ - 1 ≤ α`. -/
theorem ChiPosHalfLineRectangleStep.gap_le
    {p : CMParams} {c : ℝ} {u : ℝ → ℝ → ℝ} {δ : ℝ}
    {old new : ChiPosHalfLineRectangle p c u}
    (h : ChiPosHalfLineRectangleStep p δ old new)
    (hle : p.m + p.γ - 1 ≤ p.α) (hχ : 0 ≤ p.χ) :
    new.M ^ p.α - new.ell ^ p.α ≤
      2 * p.χ * (old.M ^ p.α - old.ell ^ p.α) + 2 * δ :=
  chiPos_squeeze_gap_step_of_le p.hm p.hγ hle hχ
    old.ell_pos h.ell_le new.ell_lt_one.le new.one_lt_M.le h.M_le
    h.floor_budget h.ceiling_budget
/-- Endgame: if every strict-margin half-line rectangle admits another round,
the co-moving solution converges to the left equilibrium `1` uniformly on
far-left half-lines. -/
theorem uniformCoMovingLeftEquilibriumConvergence_of_halfLine_successors
    (p : CMParams) {c : ℝ} {u : ℝ → ℝ → ℝ}
    (hχ : 0 ≤ p.χ) (hχ_half : p.χ < 1 / 2)
    (hle : p.m + p.γ - 1 ≤ p.α)
    (seed : ChiPosHalfLineRectangle p c u)
    (hsuccessor : ∀ δ, 0 < δ → ∀ old : ChiPosHalfLineRectangle p c u,
      Nonempty {new : ChiPosHalfLineRectangle p c u //
        ChiPosHalfLineRectangleStep p δ old new}) :
    UniformCoMovingLeftEquilibriumConvergence c u := by
  intro epsilon hepsilon
  let r : ℝ := 2 * p.χ
  let δ : ℝ := epsilon * (1 - r) / 4
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let next : ChiPosHalfLineRectangle p c u →
      ChiPosHalfLineRectangle p c u := fun old =>
    (Classical.choice (hsuccessor δ hδ old)).1
  have hnext : ∀ old : ChiPosHalfLineRectangle p c u,
      ChiPosHalfLineRectangleStep p δ old (next old) := fun old =>
    (Classical.choice (hsuccessor δ hδ old)).2
  let rectangles : ℕ → ChiPosHalfLineRectangle p c u := fun n =>
    next^[n] seed
  have hrectangleStep : ∀ n,
      ChiPosHalfLineRectangleStep p δ (rectangles n) (rectangles (n + 1)) := by
    intro n
    simpa [rectangles, Function.iterate_succ_apply'] using hnext (rectangles n)
  let gap : ℕ → ℝ := fun n =>
    (rectangles n).M ^ p.α - (rectangles n).ell ^ p.α
  have hgapStep : ∀ n, gap (n + 1) ≤ r * gap n + 2 * δ := by
    intro n
    simpa [gap, r] using (hrectangleStep n).gap_le hle hχ
  have hstationary : (2 * δ) / (1 - r) < epsilon := by
    have heq : (2 * δ) / (1 - r) = epsilon / 2 := by
      dsimp [δ]
      field_simp
      ring
    rw [heq]
    linarith
  obtain ⟨n, hgap⟩ := exists_index_affine_recurrence_lt
    hr0 hr1 (mul_nonneg (by norm_num) hδ.le) hgapStep hstationary
  refine ⟨-(rectangles n).cut, (rectangles n).start, ?_⟩
  intro t z ht hz
  have hzcut : z ≤ (rectangles n).cut := by
    have := neg_le_neg hz
    simpa using this
  have hrect := (rectangles n).bounds t ht z hzcut
  have habs := abs_sub_one_le_rpow_gap p.hα
    (rectangles n).ell_pos (rectangles n).ell_lt_one.le
    (rectangles n).one_lt_M.le hrect.1 hrect.2
  exact habs.trans_lt hgap
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The canonical positive-sensitivity orbit eventually lies in a strict
rectangle on a fixed co-moving left half-line. -/
theorem exists_initial_chiPosHalfLineRectangle
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_lt : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1)
    {c eta kappaOne : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hstrict : HasStrictWaveUpperTailBound p c U)
    (hkappaOne : kappa c < kappaOne)
    (hkappaOne_one : kappaOne < 1)
    (htail : HasWaveRightTailAsymptotic c kappaOne U)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    Nonempty
      (ChiPosHalfLineRectangle p c (wholeLineCauchyGlobalU p u₀)) := by
  obtain ⟨N, kappaTilde, D, Q, hMChiQ, hQone, hQtrap,
      hkappaTilde, _hkappaTildeOne, _hkappaTildeEta, hcond, hD1,
      _hDscaled, _hplateau, _htrap, hpersist⟩ :=
    wholeLineCauchyGlobal_exists_persistent_lowerBarrierPlateau_chi_pos_natural
      p hregime hchi hchi_lt hcritical hc hTW hreg hstrict hkappaOne
        hkappaOne_one htail hroot hetaCap u₀ hu₀ hleft hinitial
  obtain ⟨Tlower, R, d, hd, hlower⟩ :=
    wholeLineCauchyGlobal_eventual_coMoving_left_floor_of_persistent_plateau
      p u₀ hcond.hκ0 hkappaTilde hD1 hpersist
  have hchi_one : p.χ < 1 := by linarith
  obtain ⟨ellRaw, hellRaw, hellRaw_one, hfloorRawExpanded⟩ :=
    exists_ell_with_positive_rectangle_floor_margin
      p (fun _hm => hQtrap)
  have hfloorRaw : 0 < chiPosFloorGap p Q ellRaw := by
    simpa only [chiPosFloorGap, mul_assoc] using hfloorRawExpanded
  let ell : ℝ := min (d / 2) (ellRaw / 2)
  have hell : 0 < ell := by
    dsimp only [ell]
    exact lt_min (half_pos hd) (half_pos hellRaw)
  have hell_d : ell ≤ d := by
    have : ell ≤ d / 2 := by
      dsimp only [ell]
      exact min_le_left _ _
    linarith
  have hell_ellRaw : ell < ellRaw := by
    have : ell ≤ ellRaw / 2 := by
      dsimp only [ell]
      exact min_le_right _ _
    linarith
  have hell_one : ell < 1 := hell_ellRaw.trans hellRaw_one
  have hQnonneg : 0 ≤ Q := zero_le_one.trans hQone.le
  have hfloorMargin : 0 < chiPosFloorGap p Q ell := by
    have hanti := chiPosFloorGap_strictAntiOn_Ioi
      hcritical hchi.le hchi_one hQnonneg
      (show ell ∈ Set.Ioi (0 : ℝ) from hell)
      (show ellRaw ∈ Set.Ioi (0 : ℝ) from hellRaw)
      hell_ellRaw
    exact hfloorRaw.trans hanti
  have hceilingMargin : 0 < chiPosCeilingGap p ell Q := by
    simpa only [chiPosCeilingGap, mul_assoc] using
      chiPos_rectangle_ceiling_margin_pos_of_MChi_lt
        p hchi hchi_one hcritical hMChiQ hell.le
  have hlimsup := wholeLineCauchyGlobal_uniformLimsupLe_MChi_of_chi_pos
    p hchi hchi_one hcritical
      hregime.toWholeLineCauchyCeilingRegime u₀ hu₀
  obtain ⟨Tupper, hTupper⟩ := eventually_atTop.1
    (hlimsup (Q - MChi p) (sub_pos.mpr hMChiQ))
  refine ⟨
    { ell := ell
      M := Q
      start := max Tlower Tupper
      cut := R
      ell_pos := hell
      ell_lt_one := hell_one
      one_lt_M := hQone
      floor_margin := hfloorMargin
      ceiling_margin := hceilingMargin
      bounds := ?_ }⟩
  intro t ht z hz
  have htLower : Tlower ≤ t := (le_max_left _ _).trans ht
  have htUpper : Tupper ≤ t := (le_max_right _ _).trans ht
  have hlo : ell ≤ coMovingPath c
      (wholeLineCauchyGlobalU p u₀) t z := by
    exact hell_d.trans (by
      simpa only [coMovingPath] using hlower t htLower z hz)
  have hupRaw := hTupper t htUpper (z + c * t)
  have hup : coMovingPath c
      (wholeLineCauchyGlobalU p u₀) t z ≤ Q := by
    dsimp only [coMovingPath]
    linarith [hupRaw]
  exact ⟨hlo, hup⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Select the finite and raw targets for a half-line successor.  The existing
coupled rectangle selector is invoked with `delta / 2`, leaving the other half
of the successor budget for the resolver tail. -/
theorem exists_chiPos_halfLine_round_targets
    {p : CMParams} {c : ℝ} {u : ℝ → ℝ → ℝ} {delta : ℝ}
    (hcritical : p.α = p.m + p.γ - 1)
    (hchi0 : 0 ≤ p.χ) (hchi1 : p.χ < 1)
    (hdelta : 0 < delta) (old : ChiPosHalfLineRectangle p c u) :
    Nonempty (ChiPosHalfLineRoundTargets p old.ell old.M delta) := by
  obtain ⟨r⟩ := exists_chiPos_rectangle_round_targets
    hcritical hchi0 hchi1 old.ell_pos old.ell_lt_one old.one_lt_M
      old.floor_margin old.ceiling_margin (half_pos hdelta)
  have hLpos : 0 < r.L := old.ell_pos.trans r.ell_lt_L
  have hLrawpos : 0 < r.Lraw := hLpos.trans r.L_lt_Lraw
  have hL_lt_one : r.L < 1 := r.L_lt_Lraw.trans_le r.Lraw_le_one
  have hfloor_gap_pos : 0 < chiPosFloorGap p old.M r.L :=
    r.floor_raw_margin.trans
      (chiPosFloorGap_strictAntiOn_Ioi hcritical hchi0 hchi1
        (zero_le_one.trans old.one_lt_M.le)
        hLpos hLrawpos r.L_lt_Lraw)
  have hfloor_gap_le : chiPosFloorGap p old.M r.L ≤ delta / 2 :=
    chiPosFloorGap_le_iff_target_inequality.mpr r.floor_delta
  have hceiling_gap_le : chiPosCeilingGap p r.L r.A ≤ delta / 2 :=
    chiPosCeilingGap_le_iff_target_inequality.mpr r.ceiling_delta
  have hfloor_one : chiPosFloorGap p old.M 1 ≤ 0 := by
    rw [chiPosFloorGap_critical hcritical zero_lt_one]
    have hMpow : 1 ≤ old.M ^ p.γ := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow zero_le_one old.one_lt_M.le
          (zero_le_one.trans p.hγ)
    simp only [Real.one_rpow]
    nlinarith
  have hLraw_lt_one : r.Lraw < 1 := by
    rcases r.Lraw_le_one.eq_or_lt with hEq | hlt
    · have hraw := r.floor_raw_margin
      rw [hEq] at hraw
      linarith
    · exact hlt
  have hceiling_one : chiPosCeilingGap p r.L 1 ≤ 0 := by
    rw [chiPosCeilingGap_critical hcritical zero_lt_one]
    have hLpow : r.L ^ p.γ ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow hLpos.le hL_lt_one.le
          (zero_le_one.trans p.hγ)
    simp only [Real.one_rpow]
    nlinarith
  have hone_lt_Araw : 1 < r.Araw := by
    rcases r.one_le_Araw.eq_or_lt with hEq | hlt
    · have hraw := r.ceiling_raw_margin
      rw [← hEq] at hraw
      linarith
    · exact hlt
  have hone_lt_A : 1 < r.A := hone_lt_Araw.trans r.Araw_lt_A
  have hfloor_rate :
      0 < chiPosRectangleFloorRate p old.M old.ell r.Lraw :=
    chiPosRectangleFloorRate_pos old.ell_pos
      (r.ell_lt_L.trans r.L_lt_Lraw) r.floor_raw_margin
  have hceiling_rate :
      0 < chiPosRectangleCeilingRate p r.L r.Araw old.M :=
    chiPosRectangleCeilingRate_pos (zero_lt_one.trans hone_lt_Araw)
      (r.Araw_lt_A.trans r.A_lt_M) r.ceiling_raw_margin
  exact ⟨
    { r with
      L_lt_one := hL_lt_one
      one_lt_A := hone_lt_A
      floor_gap_pos := hfloor_gap_pos
      floor_gap_le_half := hfloor_gap_le
      ceiling_gap_pos := r.next_ceiling_margin
      ceiling_gap_le_half := hceiling_gap_le
      Lraw_lt_one := hLraw_lt_one
      one_lt_Araw := hone_lt_Araw
      floor_rate_pos := hfloor_rate
      ceiling_rate_pos := hceiling_rate }⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Choose one nonnegative buffer width which leaves positive reserve in both
the floor and ceiling scalar gaps.  The two coefficients are different: the
floor is capped at `Lraw`, whereas the ceiling may range up to `M`. -/
theorem exists_chiPos_halfLine_round_buffer_width
    {p : CMParams} {ell M delta G : ℝ}
    (targets : ChiPosHalfLineRoundTargets p ell M delta) :
    ∃ R : ℝ, 0 ≤ R ∧
      p.χ * targets.Lraw ^ (p.m - 1) *
          (Real.exp (-R) / 2) * G ^ p.γ <
        chiPosFloorGap p M targets.Lraw ∧
      p.χ * M ^ (p.m - 1) *
          (Real.exp (-R) / 2) * targets.L ^ p.γ <
        chiPosCeilingGap p targets.L targets.Araw := by
  let Kfloor : ℝ :=
    p.χ * targets.Lraw ^ (p.m - 1) * G ^ p.γ
  let Kceiling : ℝ :=
    p.χ * M ^ (p.m - 1) * targets.L ^ p.γ
  let K : ℝ := max Kfloor Kceiling
  let budget : ℝ := min
    (chiPosFloorGap p M targets.Lraw)
    (chiPosCeilingGap p targets.L targets.Araw)
  have hbudget : 0 < budget := by
    dsimp [budget]
    exact lt_min targets.floor_raw_margin targets.ceiling_raw_margin
  obtain ⟨R, hR, hsmall⟩ :=
    exists_nonneg_buffer_exp_defect_lt (K := K) hbudget
  have htau : 0 ≤ Real.exp (-R) / 2 := by positivity
  refine ⟨R, hR, ?_, ?_⟩
  · have hcoeff : Kfloor ≤ K := by
      dsimp [K]
      exact le_max_left _ _
    have hscaled := mul_le_mul_of_nonneg_right hcoeff htau
    calc
      p.χ * targets.Lraw ^ (p.m - 1) *
            (Real.exp (-R) / 2) * G ^ p.γ =
          Kfloor * (Real.exp (-R) / 2) := by
        dsimp [Kfloor]
        ring
      _ ≤ K * (Real.exp (-R) / 2) := hscaled
      _ < budget := hsmall
      _ ≤ chiPosFloorGap p M targets.Lraw := by
        dsimp [budget]
        exact min_le_left _ _
  · have hcoeff : Kceiling ≤ K := by
      dsimp [K]
      exact le_max_right _ _
    have hscaled := mul_le_mul_of_nonneg_right hcoeff htau
    calc
      p.χ * M ^ (p.m - 1) *
            (Real.exp (-R) / 2) * targets.L ^ p.γ =
          Kceiling * (Real.exp (-R) / 2) := by
        dsimp [Kceiling]
        ring
      _ ≤ K * (Real.exp (-R) / 2) := hscaled
      _ < budget := hsmall
      _ ≤ chiPosCeilingGap p targets.L targets.Araw := by
        dsimp [budget]
        exact min_le_right _ _
/-- Weighted compact convergence supplies a fixed far-left buffer which lies
strictly between the two raw barrier targets at every later time.  Its left
endpoint is moved far enough that the whole buffer remains inside the old
rectangle. -/
theorem exists_eventual_chiPos_farLeft_buffer
    {eta c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (heta : 0 < eta)
    (hweighted : CoMovingWeightedL2Convergence eta c u U)
    (hmod : EventuallyUniformMovingFrameSpatialModulus 0
      (coMovingPath c u) U)
    (hU : Tendsto U atBot (nhds (1 : ℝ)))
    {L A R oldCut : ℝ} (hL : L < 1) (hA : 1 < A) (hR : 0 ≤ R) :
    ∃ cut T : ℝ,
      cut ≤ oldCut ∧ cut + R ≤ oldCut ∧
      ∀ t, T ≤ t → ∀ z ∈ Set.Icc cut (cut + R),
        coMovingPath c u t z ∈ Set.Ioo L A := by
  let e : ℝ := min (1 - L) (A - 1) / 2
  have he : 0 < e := by
    dsimp [e]
    exact div_pos (lt_min (sub_pos.mpr hL) (sub_pos.mpr hA)) (by norm_num)
  have htwoeL : 2 * e ≤ 1 - L := by
    have hmin := min_le_left (1 - L) (A - 1)
    dsimp [e]
    linarith
  have htwoeA : 2 * e ≤ A - 1 := by
    have hmin := min_le_right (1 - L) (A - 1)
    dsimp [e]
    linarith
  have hUevent : ∀ᶠ z in atBot, |U z - 1| < e := by
    have hball : Metric.ball (1 : ℝ) e ∈ nhds (1 : ℝ) :=
      Metric.ball_mem_nhds _ he
    have hev := hU hball
    filter_upwards [hev] with z hz
    simpa [Metric.mem_ball, Real.dist_eq] using hz
  obtain ⟨B, hUB⟩ := eventually_atBot.1 hUevent
  let cut : ℝ := min (oldCut - (R + 1)) (B - R)
  have hcut_old : cut ≤ oldCut := by
    have h := min_le_left (oldCut - (R + 1)) (B - R)
    dsimp [cut]
    linarith
  have hcutR_old : cut + R ≤ oldCut := by
    have h := min_le_left (oldCut - (R + 1)) (B - R)
    dsimp [cut]
    linarith
  have hcutR_B : cut + R ≤ B := by
    have h := min_le_right (oldCut - (R + 1)) (B - R)
    dsimp [cut]
    linarith
  obtain ⟨T, hclose⟩ :=
    eventually_coMovingPath_close_on_Icc_of_weightedL2_of_spatialModulus
      heta hweighted hmod (a := cut) (b := cut + R) e he
  refine ⟨cut, T, hcut_old, hcutR_old, ?_⟩
  intro t ht z hz
  have hpath := abs_lt.mp (hclose t ht z hz)
  have hprofile := abs_lt.mp (hUB z (hz.2.trans hcutR_B))
  constructor <;> linarith
/-- Every strict positive-sensitivity half-line rectangle admits a buffered
successor.  The buffer width is chosen from both weighted contact reserves;
the floor and ceiling are then advanced in two consecutive restarts. -/
theorem exists_next_chiPosHalfLineRectangle
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_lt : p.χ < 1)
    (hcritical : p.α = p.m + p.γ - 1)
    {c eta : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U)
    {delta : ℝ} (hdelta : 0 < delta)
    (old : ChiPosHalfLineRectangle p c
      (wholeLineCauchyGlobalU p u₀)) :
    Nonempty {new : ChiPosHalfLineRectangle p c
        (wholeLineCauchyGlobalU p u₀) //
      ChiPosHalfLineRectangleStep p delta old new} := by
  have hceiling : WholeLineCauchyCeilingRegime p :=
    Or.inr ⟨hchi.le, Or.inr ⟨hchi_lt, hcritical⟩⟩
  have heta : 0 < eta :=
    ((weightConcreteStabilityBudget p hregime).rootMinus_pos hc).trans hroot
  have hweighted : CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) U :=
    wholeLineCauchyGlobal_coMovingWeightedL2Convergence_chi_pos_natural
      p hregime hchi hc hTW hbound hreg hroot hetaCap u₀ hu₀ hinitial
  have hmod : EventuallyUniformMovingFrameSpatialModulus 0
      (coMovingPath c (wholeLineCauchyGlobalU p u₀)) U :=
    wholeLineCauchyGlobal_eventuallyUniformMovingFrameSpatialModulus
      p hceiling u₀ hu₀ c hTW hreg
  obtain ⟨targets⟩ := exists_chiPos_halfLine_round_targets
    hcritical hchi.le hchi_lt hdelta old
  let canonicalG : ℝ := max (MChi p) ‖u₀‖
  let G : ℝ := max canonicalG old.M
  have hMG : old.M ≤ G := by
    dsimp [G]
    exact le_max_right _ _
  have hG : 0 ≤ G :=
    (zero_le_one.trans old.one_lt_M.le).trans hMG
  have hglobal : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G := by
    intro t ht x
    have hbase := wholeLineCauchyGlobal_le_max_of_chi_pos
      p hchi hchi_lt hcritical hceiling u₀ hu₀ ht x
    exact hbase.trans (by
      dsimp [G, canonicalG]
      exact le_max_left _ _)
  obtain ⟨R, hR, hfloorTail, hceilingTail⟩ :=
    exists_chiPos_halfLine_round_buffer_width (G := G) targets
  obtain ⟨cut, Tbuf, hcut_old, hcutR_old, hbuffer⟩ :=
    exists_eventual_chiPos_farLeft_buffer
      heta hweighted hmod hTW.lim_neg_inf.1
      (L := targets.Lraw) (A := targets.Araw)
      (R := R) (oldCut := old.cut)
      targets.Lraw_lt_one targets.one_lt_Araw hR
  obtain ⟨t₁, ht₁, hold_t₁, hTbuf_t₁, hfloor⟩ :=
    exists_eventual_chiPos_halfLine_floor
      p hchi hchi_lt hcritical hceiling u₀ hu₀ hleft c
      (G := G) (delta := delta) (R := R) (cut := cut) (Tbuf := Tbuf)
      old hG hMG hglobal hR hcutR_old targets hbuffer hfloorTail
  obtain ⟨t₂, _ht₁_t₂, hfinal⟩ :=
    exists_eventual_chiPos_halfLine_ceiling
      p hchi hchi_lt hcritical hceiling u₀ hu₀ hleft c
      (G := G) (delta := delta) (R := R) (cut := cut)
      (Tbuf := Tbuf) (t₁ := t₁) old hMG hglobal hR hcutR_old
      targets hbuffer ht₁ hold_t₁ hTbuf_t₁ hfloor hceilingTail
  let new : ChiPosHalfLineRectangle p c
      (wholeLineCauchyGlobalU p u₀) :=
    { ell := targets.L
      M := targets.A
      start := t₂
      cut := cut
      ell_pos := old.ell_pos.trans targets.ell_lt_L
      ell_lt_one := targets.L_lt_one
      one_lt_M := targets.one_lt_A
      floor_margin := targets.next_floor_margin
      ceiling_margin := targets.next_ceiling_margin
      bounds := hfinal }
  refine ⟨⟨new, ?_⟩⟩
  exact
    { ell_le := targets.ell_lt_L.le
      M_le := targets.A_lt_M.le
      cut_le := hcut_old
      floor_budget := by
        dsimp [new]
        linarith [targets.floor_delta]
      ceiling_budget := by
        dsimp [new]
        linarith [targets.ceiling_delta] }
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Under the positive critical regime, the canonical orbit converges
uniformly to the equilibrium `1` on sufficiently far-left co-moving
half-lines. -/
theorem
    wholeLineCauchyGlobal_uniformCoMovingLeftEquilibriumConvergence_chi_pos_natural
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1)
    {c eta kappaOne : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hstrict : HasStrictWaveUpperTailBound p c U)
    (hkappaOne : kappa c < kappaOne)
    (hkappaOne_one : kappaOne < 1)
    (htail : HasWaveRightTailAsymptotic c kappaOne U)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    UniformCoMovingLeftEquilibriumConvergence c
      (wholeLineCauchyGlobalU p u₀) := by
  obtain ⟨seed⟩ := exists_initial_chiPosHalfLineRectangle
    p hregime hchi hchi_half hcritical hc hTW hreg hstrict
      hkappaOne hkappaOne_one htail hroot hetaCap u₀ hu₀ hleft hinitial
  have hchi_one : p.χ < 1 := by linarith
  exact uniformCoMovingLeftEquilibriumConvergence_of_halfLine_successors
    p hchi.le hchi_half (by linarith [hcritical]) seed
      (fun delta hdelta old =>
        exists_next_chiPosHalfLineRectangle
          p hregime hchi hchi_one hcritical hc hTW hreg
            hstrict.hasWaveUpperTailBound hroot hetaCap u₀ hu₀ hleft
            hinitial hdelta old)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Positive-sensitivity stability: the canonical global solution converges to
the traveling wave both in the weighted `L²` norm and uniformly in the moving
frame.  No carried analytic hypothesis. -/
theorem
    wholeLineCauchyGlobal_solution_weighted_and_uniformConvergence_chi_pos_natural
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1)
    {c eta kappaOne : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hstrict : HasStrictWaveUpperTailBound p c U)
    (hkappaOne : kappa c < kappaOne)
    (hkappaOne_one : kappaOne < 1)
    (htail : HasWaveRightTailAsymptotic c kappaOne U)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    IsGlobalCauchySolutionFrom p u₀.1
        (wholeLineCauchyGlobalU p u₀) (wholeLineCauchyGlobalV p u₀) ∧
      CoMovingWeightedL2Convergence eta c (wholeLineCauchyGlobalU p u₀) U ∧
        UniformMovingFrameConvergence c (wholeLineCauchyGlobalU p u₀) U := by
  have hchi_one : p.χ < 1 := by linarith
  have hleftEq : UniformCoMovingLeftEquilibriumConvergence c
      (wholeLineCauchyGlobalU p u₀) :=
    wholeLineCauchyGlobal_uniformCoMovingLeftEquilibriumConvergence_chi_pos_natural
      p hregime hchi hchi_half hcritical hc hTW hreg hstrict
        hkappaOne hkappaOne_one htail hroot hetaCap u₀ hu₀ hleft hinitial
  exact
    wholeLineCauchyGlobal_solution_weighted_and_uniformConvergence_chi_pos_of_leftEquilibrium
      p hregime hchi hchi_one hc hTW hreg hstrict.hasWaveUpperTailBound
        hroot hetaCap u₀ hu₀ hleft hinitial hleftEq
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem solution
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2) :
    ∃ cStarStar : ℝ → ℝ, ∃ budget : WaveStabilityBudget p cStarStar,
      StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
      stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
      ∀ c : ℝ, cStarStar p.χ < c →
      ∀ U₁ V₁ U₂ V₂ : ℝ → ℝ,
        IsTravelingWave p c U₁ V₁ →
        TravelingWaveRegularity p c U₁ V₁ →
        IsTravelingWave p c U₂ V₂ →
        TravelingWaveRegularity p c U₂ V₂ →
        HasStrictWaveUpperTailBound p c U₁ →
        HasStrictWaveUpperTailBound p c U₂ →
        (∃ κ₁, weightRootMinus c budget.A budget.B < κ₁ ∧ κ₁ < 1 ∧
          HasWaveRightTailAsymptotic c κ₁ U₁ ∧
          HasWaveRightTailAsymptotic c κ₁ U₂) →
        (∀ x, U₁ x = U₂ x) ∧ (∀ x, V₁ x = V₂ x) := by
  -- the critical exponent comes from the regime's positive branch
  have hcritical : p.α = p.m + p.γ - 1 := by
    rcases hregime with hneg | hpos
    · exact absurd hneg.1 (not_lt.mpr hchi.le)
    · exact hpos.2.2
  refine ⟨correctedCStarStar p,
    weightConcreteStabilityBudget p hregime,
    correctedCStarStar_asymptotic p,
    correctedCStarStar_baseline_le p, ?_⟩
  intro c hc U₁ V₁ U₂ V₂ hTW₁ hreg₁ hTW₂ hreg₂ hstrict₁ hstrict₂ htailPair
  rcases htailPair with ⟨κ₁, hroot_κ₁, hκ₁_one, htail₁, htail₂⟩
  let budget : WaveStabilityBudget p (correctedCStarStar p) :=
    weightConcreteStabilityBudget p hregime
  have hkappa_κ₁ : kappa c < κ₁ :=
    (budget.kappa_le_rootMinus hc).trans_lt hroot_κ₁
  have hroot_cap :
      weightRootMinus c budget.A budget.B < stabilityWeightCap p :=
    (budget.cap_between c hc).1
  rcases exists_between (lt_min hroot_κ₁ hroot_cap) with
    ⟨eta, hroot_eta, heta_min⟩
  have heta_κ₁ : eta < κ₁ := lt_of_lt_of_le heta_min (min_le_left _ _)
  have heta_cap : eta < stabilityWeightCap p :=
    lt_of_lt_of_le heta_min (min_le_right _ _)
  have heta_pos : 0 < eta := (budget.rootMinus_pos hc).trans hroot_eta
  -- the second wave as an admissible datum (all χ-free)
  have hclose₂₁ : WeightedL2InitialCloseness eta U₂ U₁ :=
    WeightedL2InitialCloseness.of_common_waveRightTailAsymptotic
      heta_pos heta_κ₁ hreg₁.U_cont hreg₂.U_cont
      hstrict₁.hasWaveUpperTailBound hstrict₂.hasWaveUpperTailBound
      htail₁ htail₂
  have hU₂paper : PaperNonnegativeInitialDatum U₂ :=
    ⟨⟨travelingWave_U_uniformContinuous hTW₂ hreg₂.U_cont,
      hstrict₂.isBddFun⟩, fun x => (hTW₂.U_pos x).le⟩
  have hU₂left : StrictlyPositiveAtLeft U₂ :=
    IsTravelingWave.strictlyPositiveAtLeft hTW₂
  let w : WholeLineBUC := wholeLineBUCOfPaperCUnifBdd U₂ hU₂paper.1
  have hw₀ : ∀ x, 0 ≤ w.1 x := by
    intro x
    exact hU₂paper.2 x
  have hwleft : StrictlyPositiveAtLeft w.1 := by (exact hU₂left)
  -- the orbit of the second wave converges to BOTH profiles
  have hconvs :
      UniformMovingFrameConvergence c (wholeLineCauchyGlobalU p w) U₁ ∧
        UniformMovingFrameConvergence c (wholeLineCauchyGlobalU p w) U₂ := by
    constructor
    · have hclose : WeightedL2InitialCloseness eta w.1 U₁ := by
        exact hclose₂₁
      exact
        (wholeLineCauchyGlobal_solution_weighted_and_uniformConvergence_chi_pos_natural
          p hregime hchi hchi_half hcritical hc hTW₁ hreg₁ hstrict₁
            hkappa_κ₁ hκ₁_one htail₁ hroot_eta heta_cap w hw₀ hwleft
            hclose).2.2
    · have hrefl : WeightedL2InitialCloseness eta w.1 U₂ := by
        exact WeightedL2InitialCloseness.refl eta U₂
      exact
        (wholeLineCauchyGlobal_solution_weighted_and_uniformConvergence_chi_pos_natural
          p hregime hchi hchi_half hcritical hc hTW₂ hreg₂ hstrict₂
            hkappa_κ₁ hκ₁_one htail₂ hroot_eta heta_cap w hw₀ hwleft
            hrefl).2.2
  have hU : ∀ x, U₁ x = U₂ x :=
    UniformMovingFrameConvergence.profile_eq_of_common_orbit hconvs.1 hconvs.2
  have hU_fun : U₁ = U₂ := funext hU
  refine ⟨hU, ?_⟩
  intro x
  rw [V_eq_frozenElliptic_of_TravelingWaveRegularity
        hTW₁ hstrict₁.hasWaveUpperTailBound hreg₁,
    V_eq_frozenElliptic_of_TravelingWaveRegularity
        hTW₂ hstrict₂.hasWaveUpperTailBound hreg₂,
    hU_fun]
