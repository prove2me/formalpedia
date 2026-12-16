-- Prove2me | solution 1 for Chemotaxis.Paper1.weighted_resolver_gradient_of_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:10:20.392674+00:00
-- url     : https://prove2.me/submissions/daf9867e-57d9-4761-bfd9-2b6020056e7b

import Definitions.hex_e3.hex_4e.Def_Chemotaxis_Paper1_Lemma53Full
import Definitions.hex_f6.hex_aa.Def_Chemotaxis_Paper1_WaveRotheEllipticDerivativeKernel
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
lemma kernel_mul_abs_integrable_of_sq_integrable
    (K q : ℝ → ℝ) {C : ℝ}
    (hK_int : Integrable K) (hK_meas : Measurable K) (hK_nn : ∀ y, 0 ≤ K y)
    (hK_le : ∀ y, K y ≤ C)
    (hq_meas : Measurable q) (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable (fun y => K y * |q y|) := by
  have hKq_sq : Integrable (fun y => K y * q y ^ 2) := by
    have hraw := hq_sq.mul_bdd hK_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn y)]
        exact hK_le y)
    refine hraw.congr (Filter.Eventually.of_forall fun y => ?_)
    ring
  let f : ℝ → ℝ := fun y => Real.sqrt (K y)
  let g : ℝ → ℝ := fun y => Real.sqrt (K y) * |q y|
  have hf_sq : Integrable (fun y => f y ^ 2) := by
    refine hK_int.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp [f]
    exact (Real.sq_sqrt (hK_nn y)).symm
  have hg_sq : Integrable (fun y => g y ^ 2) := by
    refine hKq_sq.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (hK_nn y), sq_abs]
  have hf_mem : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hf_sq
  have hg_mem : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hg_sq
  have hmul : Integrable (f * g) := hf_mem.integrable_mul hg_mem
  refine hmul.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp [f, g]
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hK_nn y)]
lemma laplaceMarkovKernel_measurable (a : ℝ) :
    Measurable (Function.uncurry (laplaceMarkovKernel a)) := by
  unfold laplaceMarkovKernel Function.uncurry
  fun_prop
lemma laplaceMarkovKernel_nonneg {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    0 ≤ laplaceMarkovKernel a x y :=
  mul_nonneg (div_nonneg ha zero_le_two) (Real.exp_nonneg _)
lemma laplaceMarkovKernel_le {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    laplaceMarkovKernel a x y ≤ a / 2 := by
  unfold laplaceMarkovKernel
  have hnonpos : -a * |x - y| ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (abs_nonneg _)
  have hexp : Real.exp (-a * |x - y|) ≤ 1 :=
    Real.exp_le_one_iff.mpr hnonpos
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hexp (div_nonneg ha zero_le_two)
lemma laplaceMarkovKernel_row_integrable {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Integrable (laplaceMarkovKernel a x) := by
  unfold laplaceMarkovKernel
  exact (kernel_exp_neg_mul_abs_integrable ha x).const_mul (a / 2)
lemma laplaceMarkovKernel_row_mass {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ y : ℝ, laplaceMarkovKernel a x y = 1 := by
  unfold laplaceMarkovKernel
  rw [integral_const_mul, integral_exp_neg_mul_abs_sub ha]
  field_simp [ne_of_gt ha]
lemma laplaceMarkovKernel_col_integrable {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Integrable (fun x => laplaceMarkovKernel a x y) := by
  have h := (kernel_exp_neg_mul_abs_integrable ha y).const_mul (a / 2)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [laplaceMarkovKernel]
  rw [abs_sub_comm x y]
lemma laplaceMarkovKernel_col_mass {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∫ x : ℝ, laplaceMarkovKernel a x y = 1 := by
  have h := laplaceMarkovKernel_row_mass ha y
  simpa [laplaceMarkovKernel, abs_sub_comm] using h
theorem laplaceMarkovKernel_l2_contraction
    {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable
        (fun x => (∫ y : ℝ, laplaceMarkovKernel a x y * |q y|) ^ 2) ∧
      (∫ x : ℝ, (∫ y : ℝ, laplaceMarkovKernel a x y * |q y|) ^ 2) ≤
        ∫ y : ℝ, q y ^ 2 := by
  exact markovKernel_l2_contraction (laplaceMarkovKernel a) q
    (laplaceMarkovKernel_measurable a)
    (laplaceMarkovKernel_nonneg ha.le)
    (laplaceMarkovKernel_row_integrable ha)
    (laplaceMarkovKernel_row_mass ha)
    (laplaceMarkovKernel_col_integrable ha)
    (laplaceMarkovKernel_col_mass ha)
    hq_meas hq_sq
lemma laplaceMarkovKernel_mul_abs_integrable
    {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_sq : Integrable (fun y => q y ^ 2)) (x : ℝ) :
    Integrable (fun y => laplaceMarkovKernel a x y * |q y|) :=
  kernel_mul_abs_integrable_of_sq_integrable
    (laplaceMarkovKernel a x) q
    (laplaceMarkovKernel_row_integrable ha x)
    ((laplaceMarkovKernel_measurable a).comp
      (measurable_const.prodMk measurable_id))
    (laplaceMarkovKernel_nonneg ha.le x)
    (laplaceMarkovKernel_le ha.le x)
    hq_meas hq_sq
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Signed derivative-kernel representation for the frozen Green resolver. -/
theorem Psi_deriv_eq_frozenEllipticDerivKernel
    {s : ℝ → ℝ} (hs : IsCUnifBdd s) (x : ℝ) :
    deriv (Psi s 1 1) x =
      1 / 2 * ∫ y, frozenEllipticDerivKernel x y * s y := by
  have hfun :
      Psi s 1 1 = fun z =>
        1 / 2 * ∫ y, Real.exp (-(1 : ℝ) * |z - y|) * s y := by
    funext z
    unfold Psi
    simp only [Real.sqrt_one, mul_one]
  have hLeib := hasDerivAt_integral_exp_neg_mul_abs_sub_general
    (a := 1) one_pos hs x
  have hda := hLeib.const_mul (1 / 2)
  rw [hfun, hda.deriv]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold frozenEllipticDerivKernel
  by_cases hyx : y ≤ x
  · simp only [hyx, if_true]
    ring_nf
  · simp only [hyx, if_false]
    ring_nf
end Chemotaxis.Paper1
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem solution
    {a s : ℝ → ℝ} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1)
    (ha : Continuous a) (ha_pos : ∀ x, 0 < a x)
    (hratio : ∀ x y, a x ≤ Real.exp (k * |x - y|) * a y)
    (hs : IsCUnifBdd s)
    (hsource : Integrable (fun y => (a y * s y) ^ 2)) :
    Integrable (fun x => (a x * deriv (Psi s 1 1) x) ^ 2) ∧
      (∫ x : ℝ, (a x * deriv (Psi s 1 1) x) ^ 2) ≤
        (1 / (1 - k)) ^ 2 * ∫ y : ℝ, (a y * s y) ^ 2 := by
  have _ := hk0
  let q : ℝ → ℝ := fun y => a y * s y
  let T : ℝ → ℝ := fun x => ∫ y : ℝ,
    laplaceMarkovKernel (1 - k) x y * |q y|
  have hgap : 0 < 1 - k := by linarith
  have hq_meas : Measurable q := (ha.mul hs.1).measurable
  have hT := laplaceMarkovKernel_l2_contraction hgap hq_meas hsource
  have hc : 0 ≤ 1 / (1 - k) := one_div_nonneg.mpr hgap.le
  have hpointKernel : ∀ x y,
      a x * ((1 / 2 : ℝ) * Real.exp (-|x - y|) * |s y|) ≤
        (1 / (1 - k)) *
          (laplaceMarkovKernel (1 - k) x y * |q y|) := by
    intro x y
    have hfac : 0 ≤
        (1 / 2 : ℝ) * Real.exp (-|x - y|) * |s y| := by positivity
    have hmul := mul_le_mul_of_nonneg_right (hratio x y) hfac
    have hay : |a y| = a y := abs_of_pos (ha_pos y)
    have hqabs : |q y| = a y * |s y| := by
      dsimp [q]
      rw [abs_mul, hay]
    calc
      a x * ((1 / 2 : ℝ) * Real.exp (-|x - y|) * |s y|) ≤
          (Real.exp (k * |x - y|) * a y) *
            ((1 / 2 : ℝ) * Real.exp (-|x - y|) * |s y|) := hmul
      _ = (1 / (1 - k)) *
          (laplaceMarkovKernel (1 - k) x y * |q y|) := by
        rw [hqabs]
        unfold laplaceMarkovKernel
        have hexp :
            Real.exp (k * |x - y|) * Real.exp (-|x - y|) =
              Real.exp (-(1 - k) * |x - y|) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [show Real.exp (k * |x - y|) * a y *
            ((1 / 2 : ℝ) * Real.exp (-|x - y|) * |s y|) =
            (1 / 2 : ℝ) *
              (Real.exp (k * |x - y|) * Real.exp (-|x - y|)) *
                (a y * |s y|) by ring,
          hexp]
        have hne : 1 - k ≠ 0 := ne_of_gt hgap
        field_simp [hne]
  have hpoint : ∀ x,
      |a x * deriv (Psi s 1 1) x| ≤ (1 / (1 - k)) * T x := by
    intro x
    have hsource_int := frozenEllipticDerivKernel_mul_integrable hs x
    have habsIntegral :
        |∫ y : ℝ, frozenEllipticDerivKernel x y * s y| ≤
          ∫ y : ℝ, Real.exp (-|x - y|) * |s y| := by
      calc
        |∫ y : ℝ, frozenEllipticDerivKernel x y * s y| =
            ‖∫ y : ℝ, frozenEllipticDerivKernel x y * s y‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ∫ y : ℝ, ‖frozenEllipticDerivKernel x y * s y‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, Real.exp (-|x - y|) * |s y| := by
          apply integral_mono hsource_int.norm
          · have hbase : Integrable
                (fun y : ℝ => Real.exp (-|x - y|) * s y) := by
              simpa [Real.sqrt_one] using
                (Psi_kernel_integrable_of_isCUnifBdd
                  (l := 1) one_pos hs x)
            simpa [Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.exp_pos _)] using hbase.norm
          · intro y
            change |frozenEllipticDerivKernel x y * s y| ≤
              Real.exp (-|x - y|) * |s y|
            rw [abs_mul]
            exact mul_le_mul
              (frozenEllipticDerivKernel_abs_le x y) le_rfl
              (abs_nonneg _) (Real.exp_nonneg _)
    calc
      |a x * deriv (Psi s 1 1) x| =
          a x * ((1 / 2 : ℝ) *
            |∫ y : ℝ, frozenEllipticDerivKernel x y * s y|) := by
        rw [Psi_deriv_eq_frozenEllipticDerivKernel hs x,
          abs_mul, abs_of_pos (ha_pos x), abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ a x * ((1 / 2 : ℝ) *
          ∫ y : ℝ, Real.exp (-|x - y|) * |s y|) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left habsIntegral (by norm_num))
          (ha_pos x).le
      _ = (a x * (1 / 2 : ℝ)) *
          ∫ y : ℝ, Real.exp (-|x - y|) * |s y| := by ring
      _ = ∫ y : ℝ,
          (a x * (1 / 2 : ℝ)) *
            (Real.exp (-|x - y|) * |s y|) := by
        rw [integral_const_mul]
      _ = ∫ y : ℝ,
          a x * ((1 / 2 : ℝ) * Real.exp (-|x - y|) * |s y|) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by ring
      _ ≤ ∫ y : ℝ, (1 / (1 - k)) *
          (laplaceMarkovKernel (1 - k) x y * |q y|) := by
        apply integral_mono
        · have hbase : Integrable
              (fun y : ℝ => Real.exp (-|x - y|) * s y) := by
            simpa [Real.sqrt_one] using
              (Psi_kernel_integrable_of_isCUnifBdd
                (l := 1) one_pos hs x)
          have hbaseAbs : Integrable
              (fun y : ℝ => Real.exp (-|x - y|) * |s y|) := by
            simpa [Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.exp_pos _)] using hbase.norm
          simpa [mul_assoc] using
            (hbaseAbs.const_mul (1 / 2)).const_mul (a x)
        · exact (laplaceMarkovKernel_mul_abs_integrable
            hgap hq_meas hsource x).const_mul (1 / (1 - k))
        · exact hpointKernel x
      _ = (1 / (1 - k)) * T x := by
        dsimp [T]
        rw [integral_const_mul]
  have hderivCont : Continuous (deriv (Psi s 1 1)) := by
    have hrep : deriv (Psi s 1 1) = fun x =>
        1 / 2 * ∫ y, frozenEllipticDerivKernelShift (x - y) * s y := by
      funext x
      rw [Psi_deriv_eq_frozenEllipticDerivKernel hs x]
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      rw [frozenEllipticDerivKernel_eq_shift]
    rw [hrep]
    exact continuous_const.mul (deriv_kernel_conv_continuous hs)
  have hdom : Integrable (fun x => (1 / (1 - k)) ^ 2 * T x ^ 2) :=
    hT.1.const_mul _
  have hpointSq : ∀ x,
      (a x * deriv (Psi s 1 1) x) ^ 2 ≤
        (1 / (1 - k)) ^ 2 * T x ^ 2 := by
    intro x
    have hT0 : 0 ≤ T x := by
      dsimp [T]
      exact integral_nonneg fun y => mul_nonneg
        (laplaceMarkovKernel_nonneg hgap.le x y) (abs_nonneg _)
    have hsquare := (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg hc hT0)).mpr (hpoint x)
    simpa [sq_abs, mul_pow] using hsquare
  have hout : Integrable (fun x => (a x * deriv (Psi s 1 1) x) ^ 2) := by
    refine Integrable.mono' hdom
      ((ha.mul hderivCont).pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpointSq x
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, (a x * deriv (Psi s 1 1) x) ^ 2) ≤
        ∫ x : ℝ, (1 / (1 - k)) ^ 2 * T x ^ 2 :=
      integral_mono hout hdom hpointSq
    _ = (1 / (1 - k)) ^ 2 * ∫ x : ℝ, T x ^ 2 := by
      rw [integral_const_mul]
    _ ≤ (1 / (1 - k)) ^ 2 * ∫ y : ℝ, (a y * s y) ^ 2 :=
      mul_le_mul_of_nonneg_left hT.2 (sq_nonneg _)
