-- Prove2me | solution 1 for Chemotaxis.Paper1.paperWaveOperator_lowerBarrierRaw_nonneg_chiPos_scaled
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:38:30.717292+00:00
-- url     : https://prove2.me/submissions/c600b413-5b82-4b66-91d9-110b1abc4332

import Definitions.hex_14.hex_a0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityScaledPlateauOperatorNatural
import Mathlib
import Theorems.hex_3b.hex_c5.Thm_Chemotaxis_Paper1_PaperLemma42PositiveKTermEstimate_of_elliptic_estimates

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem scaledUpperBarrier_le_M (κ M x : ℝ) :
    scaledUpperBarrier κ M x ≤ M :=
  min_le_left _ _
theorem scaledUpperBarrier_le_scaled_exp (κ M x : ℝ) :
    scaledUpperBarrier κ M x ≤ M * Real.exp (-κ * x) :=
  min_le_right _ _
theorem InTimeWaveTrapSet.slice_cunif
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsCUnifBdd (u t) :=
  (h t ht).1
theorem InTimeWaveTrapSet.nonneg
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : ℝ) :
    0 ≤ u t x :=
  ((h t ht).2 x).1
theorem InTimeWaveTrapSet.le_scaledUpperBarrier
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : ℝ) :
    u t x ≤ scaledUpperBarrier κ M x :=
  ((h t ht).2 x).2
theorem InTimeWaveTrapSet.le_M
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : ℝ) :
    u t x ≤ M :=
  le_trans (h.le_scaledUpperBarrier ht x) (scaledUpperBarrier_le_M κ M x)
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
namespace PositivePaperLemma42ExactConditions
theorem chi_abs_eq
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    |p.χ| = p.χ :=
  abs_of_nonneg h.hχ_nonneg
theorem kappaTilde_le_one
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    κtilde ≤ 1 := by
  exact le_trans h.hrange
      (le_trans (min_le_right _ _) (min_le_right _ _))
theorem kappaTilde_le_one_plus_alpha_mul_kappa
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    κtilde ≤ (p.α + 1) * κ := by
  have hle : κtilde ≤ (1 + p.α) * κ :=
    le_trans h.hrange (min_le_left _ _)
  convert hle using 1
  ring
theorem den_pos
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    0 < paperSpeedDenominator c κtilde := by
  simpa [paperSpeedDenominator] using
    lowerBarrierRaw_speed_denominator_pos h.hκ0 h.hκ1 h.hgap
      h.kappaTilde_le_one h.hc
end PositivePaperLemma42ExactConditions
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
theorem paperSubsolutionK_nonneg_of_positive_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    0 ≤ paperSubsolutionK M κ κtilde p.m p.γ :=
  paperSubsolutionK_nonneg
    (le_trans zero_le_one h.hM) h.hκ0.le (le_trans h.hκ0.le h.hgap.le)
    (le_trans zero_le_one p.hm) (le_trans zero_le_one p.hγ)
theorem paperDMin_pos_of_positive_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    0 < paperDMin p.χ M κ κtilde p.m p.γ c := by
  unfold paperDMin
  have hnum_pos :
      0 < 1 + |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ := by
    have hmul_nonneg :
        0 ≤ |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ :=
      mul_nonneg (abs_nonneg p.χ)
        (paperSubsolutionK_nonneg_of_positive_conditions h)
    linarith
  exact div_pos hnum_pos h.den_pos
theorem D_pos_of_positive_paperDMin_lt
    {p : CMParams} {c κ κtilde M D : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D) :
    0 < D :=
  lt_trans (paperDMin_pos_of_positive_conditions h) hD
theorem lowerBarrierRaw_pos_on_positive_paper_region
    {p : CMParams} {c κ κtilde M D x : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D)) :
    0 < lowerBarrierRaw κ κtilde D x := by
  exact lowerBarrierRaw_pos_of_xminus_lt
    (sub_pos.mpr h.hgap) (D_pos_of_positive_paperDMin_lt h hD) hx
theorem PaperLemma42EllipticVEstimate_of_positive_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    PaperLemma42EllipticVEstimate p κ M := by
  intro u hu x hx
  by_cases hcrit : p.γ * κ = 1
  · rw [paperEllipticVxBound, if_pos hcrit]
    exact frozenElliptic_le_paperVxBound_critical hcrit hcond.hM hu hx
  · by_cases hsub : p.γ * κ < 1
    · rw [paperEllipticVxBound, if_neg hcrit, if_pos hsub]
      exact frozenElliptic_le_paperVxBound_subcritical hcond.hκ0 hsub hu x
    · have hsuper : 1 < p.γ * κ :=
        lt_of_le_of_ne (le_of_not_gt hsub) (Ne.symm hcrit)
      rw [paperEllipticVxBound, if_neg hcrit, if_neg hsub]
      exact frozenElliptic_le_paperVxBound_supercritical hsuper hcond.hM hu hx
theorem PaperLemma42EllipticVxEstimate_of_positive_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    PaperLemma42EllipticVxEstimate p κ M := by
  intro u hu x hx
  have hVx_abs := frozenElliptic_deriv_abs_le p hu.cunif_bdd hu.nonneg x
  refine le_trans hVx_abs ?_
  exact PaperLemma42EllipticVEstimate_of_positive_conditions hcond u hu x hx
theorem PaperLemma42LogisticEstimate_of_positive_conditions
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D) :
    PaperLemma42LogisticEstimate p c κ κtilde M D := by
  intro u hu x hx
  have hgap_pos : 0 < κtilde - κ := sub_pos.mpr hcond.hgap
  have hx_nonneg : 0 ≤ x := by
    exact le_trans
      (lowerBarrierXMinus_nonneg_of_one_le_D hgap_pos hD_ge_one) hx.le
  have hD_pos : 0 < D := D_pos_of_positive_paperDMin_lt hcond hD
  have hW_pos :
      0 < lowerBarrierRaw κ κtilde D x :=
    lowerBarrierRaw_pos_of_xminus_lt hgap_pos hD_pos hx
  have hW_le_exp :
      lowerBarrierRaw κ κtilde D x ≤ Real.exp (-κ * x) :=
    lowerBarrierRaw_le_exp hD_pos.le
  have hα1_pos : 0 < p.α + 1 := by linarith [p.hα]
  have hpow :
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ p.α =
        (lowerBarrierRaw κ κtilde D x) ^ (p.α + 1) := by
    calc
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ p.α =
        (lowerBarrierRaw κ κtilde D x) ^ (1 : ℝ) *
          (lowerBarrierRaw κ κtilde D x) ^ p.α := by
          rw [Real.rpow_one]
      _ = (lowerBarrierRaw κ κtilde D x) ^ ((1 : ℝ) + p.α) := by
          rw [← Real.rpow_add hW_pos]
      _ = (lowerBarrierRaw κ κtilde D x) ^ (p.α + 1) := by
          congr 1
          ring
  rw [hpow]
  calc
    (lowerBarrierRaw κ κtilde D x) ^ (p.α + 1)
        ≤ (Real.exp (-κ * x)) ^ (p.α + 1) :=
      Real.rpow_le_rpow hW_pos.le hW_le_exp hα1_pos.le
    _ = Real.exp (-(p.α + 1) * κ * x) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    _ ≤ Real.exp (-κtilde * x) := by
      apply Real.exp_le_exp.mpr
      have hκtilde_le := hcond.kappaTilde_le_one_plus_alpha_mul_kappa
      nlinarith
theorem PaperLemma42PositiveKTermEstimate_of_positive_conditions
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D) :
    PaperLemma42PositiveKTermEstimate p c κ κtilde M D :=
  PaperLemma42PositiveKTermEstimate_of_elliptic_estimates hcond hD hD_ge_one
    (PaperLemma42EllipticVEstimate_of_positive_conditions hcond)
    (PaperLemma42EllipticVxEstimate_of_positive_conditions hcond)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set MeasureTheory Real
noncomputable section
namespace Chemotaxis.Paper1
/-- A nonnegative profile bounded by both `M` and a scaled exponential becomes
a member of the normalized paper trap after division by the tail scale. -/
theorem inWaveTrapSet_div_of_uniform_and_scaled_exp_bounds
    {u : ℝ → ℝ} {kappa M Q : ℝ}
    (hQ : 0 < Q) (hu : IsCUnifBdd u)
    (hu0 : ∀ x, 0 ≤ u x)
    (huM : ∀ x, u x ≤ M)
    (huexp : ∀ x, u x ≤ Q * Real.exp (-kappa * x)) :
    InWaveTrapSet kappa (max 1 (M / Q)) (fun x => u x / Q) := by
  constructor
  · constructor
    · exact hu.1.div_const Q
    · rcases hu.2 with ⟨A, hA⟩
      refine ⟨A / |Q|, ?_⟩
      intro x
      rw [abs_div]
      exact div_le_div_of_nonneg_right (hA x) (abs_nonneg Q)
  · intro x
    constructor
    · exact div_nonneg (hu0 x) hQ.le
    · apply le_min
      · exact ((div_le_div_iff_of_pos_right hQ).2 (huM x)).trans
          (le_max_right _ _)
      · exact (div_le_iff₀ hQ).2 (by simpa [mul_comm] using huexp x)
/-- Exact homogeneity of the unit frozen elliptic resolver under a positive
amplitude normalization. -/
theorem frozenElliptic_eq_rpow_mul_div_profile
    (p : CMParams) {u : ℝ → ℝ} {Q : ℝ}
    (hQ : 0 < Q) (hu : ∀ x, 0 ≤ u x) (x : ℝ) :
    frozenElliptic p u x = Q ^ p.γ *
      frozenElliptic p (fun y => u y / Q) x := by
  unfold frozenElliptic Psi
  have hQ0 : 0 ≤ Q := hQ.le
  have hQpow : 0 < Q ^ p.γ := Real.rpow_pos_of_pos hQ _
  have hsource : ∀ y,
      (u y / Q) ^ p.γ = (u y) ^ p.γ / Q ^ p.γ := by
    intro y
    exact Real.div_rpow (hu y) hQ0 p.γ
  simp_rw [hsource]
  have hkernel :
      (fun y : ℝ => Real.exp (-Real.sqrt 1 * |x - y|) *
        ((u y) ^ p.γ / Q ^ p.γ)) =
      fun y : ℝ =>
        (Real.exp (-Real.sqrt 1 * |x - y|) * (u y) ^ p.γ) /
          Q ^ p.γ := by
    funext y
    ring
  rw [hkernel, MeasureTheory.integral_div]
  field_simp [ne_of_gt hQpow]
/-- The frozen resolver derivative has the same exact amplitude scaling. -/
theorem frozenElliptic_deriv_eq_rpow_mul_div_profile
    (p : CMParams) {u : ℝ → ℝ} {Q : ℝ}
    (hQ : 0 < Q) (hu : ∀ x, 0 ≤ u x) (x : ℝ) :
    deriv (frozenElliptic p u) x = Q ^ p.γ *
      deriv (frozenElliptic p (fun y => u y / Q)) x := by
  have hfun : frozenElliptic p u = fun z => Q ^ p.γ *
      frozenElliptic p (fun y => u y / Q) z := by
    funext z
    exact frozenElliptic_eq_rpow_mul_div_profile p hQ hu z
  rw [hfun, deriv_const_mul_field]
/-- Every slice of the paper's scaled finite-time trap becomes a normalized
coefficient-one wave-trap profile after division by its common scale. -/
theorem InTimeWaveTrapSet.div_slice_inWaveTrapSet_one
    {kappa M T : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : 0 < M) (h : InTimeWaveTrapSet kappa M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    InWaveTrapSet kappa 1 (fun x => u t x / M) := by
  have hraw := inWaveTrapSet_div_of_uniform_and_scaled_exp_bounds
    hM (h.slice_cunif ht) (fun x => h.nonneg ht x)
      (fun x => h.le_M ht x)
      (fun x => (h.le_scaledUpperBarrier ht x).trans
        (scaledUpperBarrier_le_scaled_exp kappa M x))
  simpa [div_self (ne_of_gt hM)] using hraw
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem paperDMin_one_le_paperScaledDMin_pos
    (p : CMParams) {Q c kappa kappaTilde : ℝ}
    (hcond : PositivePaperLemma42ExactConditions
      p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q) :
    paperDMin p.χ 1 kappa kappaTilde p.m p.γ c ≤
      paperScaledDMin p Q kappa kappaTilde c := by
  have hQpow : 1 ≤ Q ^ p.γ :=
    Real.one_le_rpow hQ (by linarith [p.hγ])
  have hK0 :
      0 ≤ paperSubsolutionK 1 kappa kappaTilde p.m p.γ :=
    paperSubsolutionK_nonneg_of_positive_conditions hcond
  have hnum :
      1 + |p.χ| * paperSubsolutionK 1 kappa kappaTilde p.m p.γ ≤
        1 + |p.χ| * paperScaledSubsolutionK p Q kappa kappaTilde := by
    dsimp [paperScaledSubsolutionK]
    nlinarith [abs_nonneg p.χ,
      mul_le_mul_of_nonneg_right hQpow hK0]
  exact (div_le_div_iff_of_pos_right hcond.den_pos).2 hnum
/-- The two adverse resolver terms in the positive ledger scale together by
exactly `Q^gamma` after normalizing a scaled trap slice by `Q`. -/
theorem paperLemma42_positive_KTerm_le_scaled_of_inTimeWaveTrapSet
    (p : CMParams) {Q T c kappa kappaTilde D t x : ℝ}
    (hcond : PositivePaperLemma42ExactConditions
      p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q)
    (hD : paperScaledDMin p Q kappa kappaTilde c < D)
    (hD1 : 1 ≤ D)
    {q : ℝ → ℝ → ℝ} (htrap : InTimeWaveTrapSet kappa Q T q)
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus kappa kappaTilde D)) :
    p.m * (lowerBarrierRaw kappa kappaTilde D x) ^ (p.m - 1) *
          |deriv (frozenElliptic p (q t)) x| *
          |deriv (lowerBarrierRaw kappa kappaTilde D) x| +
        lowerBarrierRaw kappa kappaTilde D x *
          (lowerBarrierRaw kappa kappaTilde D x) ^ (p.m - 1) *
          frozenElliptic p (q t) x ≤
      paperScaledSubsolutionK p Q kappa kappaTilde *
        Real.exp (-kappaTilde * x) := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hDbase :
      paperDMin p.χ 1 kappa kappaTilde p.m p.γ c < D :=
    lt_of_le_of_lt
      (paperDMin_one_le_paperScaledDMin_pos p hcond hQ) hD
  have hnorm : InWaveTrapSet kappa 1 (fun y => q t y / Q) :=
    htrap.div_slice_inWaveTrapSet_one hQpos ht
  have hbase :=
    (PaperLemma42PositiveKTermEstimate_of_positive_conditions
      hcond hDbase hD1) (fun y => q t y / Q) hnorm x hx
  have hQpow0 : 0 ≤ Q ^ p.γ := Real.rpow_nonneg hQpos.le _
  rw [frozenElliptic_deriv_eq_rpow_mul_div_profile p hQpos
      (fun y => htrap.nonneg ht y) x,
    frozenElliptic_eq_rpow_mul_div_profile p hQpos
      (fun y => htrap.nonneg ht y) x,
    abs_mul, abs_of_nonneg hQpow0]
  dsimp [paperScaledSubsolutionK]
  calc
    p.m * (lowerBarrierRaw kappa kappaTilde D x) ^ (p.m - 1) *
          (Q ^ p.γ *
            |deriv (frozenElliptic p (fun y => q t y / Q)) x|) *
          |deriv (lowerBarrierRaw kappa kappaTilde D) x| +
        lowerBarrierRaw kappa kappaTilde D x *
          (lowerBarrierRaw kappa kappaTilde D x) ^ (p.m - 1) *
          (Q ^ p.γ * frozenElliptic p (fun y => q t y / Q) x) =
        Q ^ p.γ *
          (p.m * (lowerBarrierRaw kappa kappaTilde D x) ^ (p.m - 1) *
              |deriv (frozenElliptic p (fun y => q t y / Q)) x| *
              |deriv (lowerBarrierRaw kappa kappaTilde D) x| +
            lowerBarrierRaw kappa kappaTilde D x *
              (lowerBarrierRaw kappa kappaTilde D x) ^ (p.m - 1) *
              frozenElliptic p (fun y => q t y / Q) x) := by ring
    _ ≤ Q ^ p.γ *
          (paperSubsolutionK 1 kappa kappaTilde p.m p.γ *
            Real.exp (-kappaTilde * x)) :=
      mul_le_mul_of_nonneg_left hbase hQpow0
    _ = Q ^ p.γ * paperSubsolutionK 1 kappa kappaTilde p.m p.γ *
          Real.exp (-kappaTilde * x) := by ring
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
open Chemotaxis

theorem solution
    (p : CMParams) {Q T c kappa kappaTilde D t x : ℝ}
    (hcond : PositivePaperLemma42ExactConditions
      p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q)
    (hD : paperScaledDMin p Q kappa kappaTilde c < D)
    (hD1 : 1 ≤ D)
    {q : ℝ → ℝ → ℝ} (htrap : InTimeWaveTrapSet kappa Q T q)
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus kappa kappaTilde D)) :
    0 ≤ paperWaveOperator p c (q t)
      (lowerBarrierRaw kappa kappaTilde D) x := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hDbase :
      paperDMin p.χ 1 kappa kappaTilde p.m p.γ c < D :=
    lt_of_le_of_lt
      (paperDMin_one_le_paperScaledDMin_pos p hcond hQ) hD
  have hnorm : InWaveTrapSet kappa 1 (fun y => q t y / Q) :=
    htrap.div_slice_inWaveTrapSet_one hQpos ht
  have hlog :=
    (PaperLemma42LogisticEstimate_of_positive_conditions
      hcond hDbase hD1) (fun y => q t y / Q) hnorm x hx
  have hK := paperLemma42_positive_KTerm_le_scaled_of_inTimeWaveTrapSet
    p hcond hQ hD hD1 htrap ht hx
  set W : ℝ → ℝ := lowerBarrierRaw kappa kappaTilde D with hWdef
  set V : ℝ → ℝ := frozenElliptic p (q t) with hVdef
  have hW_pos : 0 < W x := by
    rw [hWdef]
    exact lowerBarrierRaw_pos_on_positive_paper_region hcond hDbase hx
  have hW_nonneg : 0 ≤ W x := hW_pos.le
  have hlog_nonneg : 0 ≤ W x * (W x) ^ p.α :=
    mul_nonneg hW_nonneg (Real.rpow_nonneg hW_nonneg _)
  have hlog_weight :
      (1 - |p.χ|) * (W x * (W x) ^ p.α) ≤
        Real.exp (-kappaTilde * x) := by
    have hmul :
        (1 - |p.χ|) * (W x * (W x) ^ p.α) ≤
          W x * (W x) ^ p.α := by
      have hcoef_le_one : 1 - |p.χ| ≤ 1 :=
        sub_le_self _ (abs_nonneg p.χ)
      nlinarith
    exact hmul.trans (by simpa only [W] using hlog)
  have hχK := mul_le_mul_of_nonneg_left hK (abs_nonneg p.χ)
  have hbad :
      paperLemma42PositiveBadTerm p (q t) W x ≤
        (1 + |p.χ| * paperScaledSubsolutionK p Q kappa kappaTilde) *
          Real.exp (-kappaTilde * x) := by
    dsimp [paperLemma42PositiveBadTerm]
    calc
      (1 - |p.χ|) * (W x * (W x) ^ p.α) +
          |p.χ| *
            (p.m * (W x) ^ (p.m - 1) *
                |deriv (frozenElliptic p (q t)) x| * |deriv W x| +
              W x * (W x) ^ (p.m - 1) * frozenElliptic p (q t) x)
          ≤ Real.exp (-kappaTilde * x) +
              |p.χ| *
                (paperScaledSubsolutionK p Q kappa kappaTilde *
                  Real.exp (-kappaTilde * x)) :=
        add_le_add hlog_weight hχK
      _ = (1 + |p.χ| *
              paperScaledSubsolutionK p Q kappa kappaTilde) *
            Real.exp (-kappaTilde * x) := by ring
  set lin : ℝ :=
    D * paperSpeedDenominator c kappaTilde * Real.exp (-kappaTilde * x)
  set chem : ℝ :=
    -p.χ * p.m * (W x) ^ (p.m - 1) * deriv V x * deriv W x
  set vBad : ℝ := |p.χ| * (W x * (W x) ^ (p.m - 1) * V x)
  set logistic : ℝ := W x * (W x) ^ p.α
  set derivBad : ℝ :=
    |p.χ| * (p.m * (W x) ^ (p.m - 1) *
      |deriv V x| * |deriv W x|)
  have hWpow_nonneg : 0 ≤ (W x) ^ (p.m - 1) :=
    Real.rpow_nonneg hW_nonneg _
  have hχ_abs : p.χ = |p.χ| := by
    rw [hcond.chi_abs_eq]
  have hcoef_nonneg :
      0 ≤ |p.χ| * (p.m * (W x) ^ (p.m - 1)) := by
    exact mul_nonneg (abs_nonneg p.χ)
      (mul_nonneg (le_trans zero_le_one p.hm) hWpow_nonneg)
  have hprod_upper :
      deriv V x * deriv W x ≤ |deriv V x| * |deriv W x| := by
    have h := le_abs_self (deriv V x * deriv W x)
    rwa [abs_mul] at h
  have hchem_lower : -derivBad ≤ chem := by
    have hmul := mul_le_mul_of_nonpos_left hprod_upper
      (neg_nonpos.mpr hcoef_nonneg)
    calc
      -derivBad =
          -(|p.χ| * (p.m * (W x) ^ (p.m - 1))) *
            (|deriv V x| * |deriv W x|) := by
          dsimp [derivBad]
          ring
      _ ≤ -(|p.χ| * (p.m * (W x) ^ (p.m - 1))) *
            (deriv V x * deriv W x) := hmul
      _ = chem := by
          dsimp [chem]
          rw [hχ_abs, abs_of_nonneg (abs_nonneg p.χ)]
          ring
  have hpow_alpha_raw :
      (lowerBarrierRaw kappa kappaTilde D x) ^ (p.m + p.γ - 1) =
        (lowerBarrierRaw kappa kappaTilde D x) ^ p.α := by
    rw [hcond.hα_eq]
  have hop :
      paperWaveOperator p c (q t) W x =
        lin + chem - vBad - (1 - |p.χ|) * logistic := by
    rw [hWdef]
    rw [paperWaveOperator_lowerBarrierRaw_eq_of_kappa_speed p (q t) x
      (ne_of_gt hcond.hκ0) hcond.hc]
    dsimp [lin, chem, vBad, logistic]
    rw [hVdef, hWdef, hχ_abs, hpow_alpha_raw,
      abs_of_nonneg (abs_nonneg p.χ)]
    ring_nf
  have hbad_eq :
      paperLemma42PositiveBadTerm p (q t) W x =
        (1 - |p.χ|) * logistic + derivBad + vBad := by
    dsimp [paperLemma42PositiveBadTerm, logistic, derivBad, vBad]
    rw [hVdef]
    ring
  have hop_lower :
      lin - paperLemma42PositiveBadTerm p (q t) W x ≤
        paperWaveOperator p c (q t) W x := by
    rw [hbad_eq, hop]
    nlinarith [hchem_lower]
  have hmargin :
      0 < D * paperSpeedDenominator c kappaTilde - 1 -
        |p.χ| * paperScaledSubsolutionK p Q kappa kappaTilde := by
    dsimp [paperScaledDMin] at hD
    rw [div_lt_iff₀ hcond.den_pos] at hD
    linarith
  have hleft :
      (D * paperSpeedDenominator c kappaTilde - 1 -
          |p.χ| * paperScaledSubsolutionK p Q kappa kappaTilde) *
          Real.exp (-kappaTilde * x) =
        lin -
          (1 + |p.χ| *
            paperScaledSubsolutionK p Q kappa kappaTilde) *
            Real.exp (-kappaTilde * x) := by
    dsimp [lin]
    ring
  calc
    0 ≤ (D * paperSpeedDenominator c kappaTilde - 1 -
          |p.χ| * paperScaledSubsolutionK p Q kappa kappaTilde) *
          Real.exp (-kappaTilde * x) :=
      mul_nonneg hmargin.le (Real.exp_nonneg _)
    _ = lin -
          (1 + |p.χ| *
            paperScaledSubsolutionK p Q kappa kappaTilde) *
            Real.exp (-kappaTilde * x) := hleft
    _ ≤ lin - paperLemma42PositiveBadTerm p (q t) W x :=
      sub_le_sub_left hbad lin
    _ ≤ paperWaveOperator p c (q t) W x := hop_lower
