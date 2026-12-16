-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_restart_spatialDQ_identity
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:44:20.55694+00:00
-- url     : https://prove2.me/submissions/30bf02c0-50b6-43a3-a906-dcb9e22273f0

import Definitions.hex_26.hex_4c.Def_Chemotaxis_Paper1_WholeLineCauchySemigroupRestart
import Definitions.hex_39.hex_cf.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDQCommutation
import Definitions.hex_96.hex_61.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPositiveRestartDQ
import Mathlib
import Theorems.hex_b2.hex_f8.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_coMoving_restart_identity

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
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
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The moving-frame heat operator commutes with a spatial translation. -/
theorem movingFrameHeatOp_eval_shift_eq_input_shift
    (c t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    movingFrameHeatOp c t f (x + d) =
      movingFrameHeatOp c t (fun y => f (y + d)) x := by
  unfold movingFrameHeatOp
  rw [show x + d + c * t = (x + c * t) + d by ring]
  exact wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    t d f (x + c * t)
/-- The moving-frame heat-gradient operator commutes with the same spatial
translation. -/
theorem movingFrameHeatGradOp_eval_shift_eq_input_shift
    (c t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    movingFrameHeatGradOp c t f (x + d) =
      movingFrameHeatGradOp c t (fun y => f (y + d)) x := by
  unfold movingFrameHeatGradOp
  rw [show x + d + c * t = (x + c * t) + d by ring]
  exact wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    t d f (x + c * t)
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem spatialDifferenceQuotient_movingFrameHeatOp_buc
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (wholeLineBUCSpatialDifferenceQuotientCLM h u).1 x := by
  have hlin :
      wholeLineCauchyHeatBUC t ht
          (wholeLineBUCSpatialDifferenceQuotientCLM h u) =
        h⁻¹ • (wholeLineCauchyHeatBUC t ht
            (wholeLineBUCTranslate h u) -
          wholeLineCauchyHeatBUC t ht u) := by
    rw [← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply]
    change wholeLineCauchyHeatBUCCLM t ht
        (h⁻¹ • (wholeLineBUCTranslate h u - u)) = _
    rw [map_smul]
    exact congrArg (fun z : WholeLineBUC => h⁻¹ • z)
      (map_sub (wholeLineCauchyHeatBUCCLM t ht)
        (wholeLineBUCTranslate h u) u)
  have hlinval :
      wholeLineCauchyHeatOp t
          (wholeLineBUCSpatialDifferenceQuotientCLM h u).1
          (x + c * t) =
        h⁻¹ * (wholeLineCauchyHeatOp t
            (wholeLineBUCTranslate h u).1 (x + c * t) -
          wholeLineCauchyHeatOp t u.1 (x + c * t)) := by
    simpa only [wholeLineCauchyHeatBUC_apply,
      Submodule.coe_smul, Submodule.coe_sub,
      BoundedContinuousFunction.coe_smul,
      BoundedContinuousFunction.coe_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
      congrArg (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  change spatialDifferenceQuotient h
      (movingFrameHeatOp c t u.1) x = _
  rw [spatialDifferenceQuotient,
    movingFrameHeatOp_eval_shift_eq_input_shift]
  change
    (wholeLineCauchyHeatOp t (wholeLineBUCTranslate h u).1
          (x + c * t) -
        wholeLineCauchyHeatOp t u.1 (x + c * t)) / h = _
  rw [div_eq_mul_inv]
  simpa [movingFrameHeatOp, mul_comm] using hlinval.symm
theorem spatialDifferenceQuotient_movingFrameHeatGradOp_buc
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatGradOp c t u.1) x =
      movingFrameHeatGradOp c t
        (wholeLineBUCSpatialDifferenceQuotientCLM h u).1 x := by
  have hlin :
      wholeLineCauchyHeatGradientBUC t ht
          (wholeLineBUCSpatialDifferenceQuotientCLM h u) =
        h⁻¹ • (wholeLineCauchyHeatGradientBUC t ht
            (wholeLineBUCTranslate h u) -
          wholeLineCauchyHeatGradientBUC t ht u) := by
    rw [← wholeLineCauchyHeatGradientBUCCLM_apply,
      ← wholeLineCauchyHeatGradientBUCCLM_apply,
      ← wholeLineCauchyHeatGradientBUCCLM_apply]
    change wholeLineCauchyHeatGradientBUCCLM t ht
        (h⁻¹ • (wholeLineBUCTranslate h u - u)) = _
    rw [map_smul]
    exact congrArg (fun z : WholeLineBUC => h⁻¹ • z)
      (map_sub (wholeLineCauchyHeatGradientBUCCLM t ht)
        (wholeLineBUCTranslate h u) u)
  have hlinval :
      wholeLineCauchyHeatGradOp t
          (wholeLineBUCSpatialDifferenceQuotientCLM h u).1
          (x + c * t) =
        h⁻¹ * (wholeLineCauchyHeatGradOp t
            (wholeLineBUCTranslate h u).1 (x + c * t) -
          wholeLineCauchyHeatGradOp t u.1 (x + c * t)) := by
    simpa only [wholeLineCauchyHeatGradientBUC_apply,
      Submodule.coe_smul, Submodule.coe_sub,
      BoundedContinuousFunction.coe_smul,
      BoundedContinuousFunction.coe_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
      congrArg (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  change spatialDifferenceQuotient h
      (movingFrameHeatGradOp c t u.1) x = _
  rw [spatialDifferenceQuotient,
    movingFrameHeatGradOp_eval_shift_eq_input_shift]
  change
    (wholeLineCauchyHeatGradOp t (wholeLineBUCTranslate h u).1
          (x + c * t) -
        wholeLineCauchyHeatGradOp t u.1 (x + c * t)) / h = _
  rw [div_eq_mul_inv]
  simpa [movingFrameHeatGradOp, mul_comm] using hlinval.symm
theorem spatialDifferenceQuotient_movingFrameHeatOp
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (spatialDifferenceQuotient h u.1) x := by
  simpa only [wholeLineBUCSpatialDifferenceQuotientCLM_coe] using
    spatialDifferenceQuotient_movingFrameHeatOp_buc
      ht c h u x
theorem spatialDifferenceQuotient_movingFrameHeatGradOp
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatGradOp c t u.1) x =
      movingFrameHeatGradOp c t
        (spatialDifferenceQuotient h u.1) x := by
  simpa only [wholeLineBUCSpatialDifferenceQuotientCLM_coe] using
    spatialDifferenceQuotient_movingFrameHeatGradOp_buc
      ht c h u x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineBUC_intervalIntegrable_eval
    {a b : ℝ} {F : ℝ → WholeLineBUC}
    (hF : IntervalIntegrable F volume a b) (x : ℝ) :
    IntervalIntegrable (fun s => (F s).1 x) volume a b := by
  constructor
  · have hFi : Integrable F (volume.restrict (Set.Ioc a b)) := hF.1
    exact hFi.norm.mono'
      ((wholeLineBUCEvalCLM x).continuous.comp_aestronglyMeasurable
        hFi.aestronglyMeasurable)
      (Eventually.of_forall fun s => by
        simpa only [Real.norm_eq_abs] using
          WholeLineBUC.abs_apply_le_norm (F s) x)
  · have hFi : Integrable F (volume.restrict (Set.Ioc b a)) := hF.2
    exact hFi.norm.mono'
      ((wholeLineBUCEvalCLM x).continuous.comp_aestronglyMeasurable
        hFi.aestronglyMeasurable)
      (Eventually.of_forall fun s => by
        simpa only [Real.norm_eq_abs] using
          WholeLineBUC.abs_apply_le_norm (F s) x)
theorem spatialDifferenceQuotient_intervalIntegral
    {a b h x : ℝ} {F : ℝ → ℝ → ℝ}
    (hFx : IntervalIntegrable (fun s => F s x) volume a b)
    (hFxh : IntervalIntegrable (fun s => F s (x + h)) volume a b) :
    spatialDifferenceQuotient h (fun y => ∫ s in a..b, F s y) x =
      ∫ s in a..b, spatialDifferenceQuotient h (F s) x := by
  unfold spatialDifferenceQuotient
  change ((∫ s in a..b, F s (x + h)) -
      ∫ s in a..b, F s x) / h =
    ∫ s in a..b, (F s (x + h) - F s x) / h
  rw [← intervalIntegral.integral_sub hFxh hFx]
  simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
theorem wholeLineCauchyCoMovingGradientIntegrand_intervalIntegrable
    (p : CMParams) {M T a t c : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ha : 0 ≤ a) (hat : a ≤ t)
    (U : WholeLineBUCTrajectory T) (x : ℝ) :
    IntervalIntegrable (fun s =>
      movingFrameHeatGradOp c (t - s)
        (wholeLineCauchyCoMovingFluxSource p c hM hT U s) x)
      volume a t := by
  have ht : 0 ≤ t := ha.trans hat
  have hfull := wholeLineCauchyGradientBUCIntegrand_intervalIntegrable
    p hM hT U ht
  have hbase : IntervalIntegrable
      (wholeLineCauchyGradientBUCIntegrand p hM hT U t)
      volume a t := by
    apply hfull.mono_set
    rw [Set.uIcc_of_le hat, Set.uIcc_of_le ht]
    exact Set.Icc_subset_Icc_left ha
  let X : ℝ := x + c * t
  have heval := wholeLineBUC_intervalIntegrable_eval hbase X
  apply heval.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (Measure.ae_ne volume t)] with s hs hne
  rw [Set.uIoc_of_le hat] at hs
  have hlag : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
  unfold wholeLineCauchyGradientBUCIntegrand
  have htotal : wholeLineCauchyHeatGradientBUCTotal (t - s)
        (wholeLineCauchyFluxSourceTrajectory p hM hT U s) =
      wholeLineCauchyHeatGradientBUC (t - s) hlag
        (wholeLineCauchyFluxSourceTrajectory p hM hT U s) := by
    simp [wholeLineCauchyHeatGradientBUCTotal, hlag]
  rw [htotal, wholeLineCauchyHeatGradientBUC_apply]
  unfold movingFrameHeatGradOp wholeLineCauchyCoMovingFluxSource
  rw [show X = (x + c * (t - s)) + c * s by dsimp [X]; ring]
  exact wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    (t - s) (c * s)
      (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1
      (x + c * (t - s))
theorem wholeLineCauchyCoMovingValueIntegrand_intervalIntegrable
    (p : CMParams) {M T a t c : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ha : 0 ≤ a) (hat : a ≤ t)
    (U : WholeLineBUCTrajectory T) (x : ℝ) :
    IntervalIntegrable (fun s =>
      movingFrameHeatOp c (t - s)
        (wholeLineCauchyCoMovingReactionSource p c hM hT U s) x)
      volume a t := by
  have ht : 0 ≤ t := ha.trans hat
  have hfull := wholeLineCauchyValueBUCIntegrand_intervalIntegrable
    p hM hT U ht
  have hbase : IntervalIntegrable
      (wholeLineCauchyValueBUCIntegrand p hM hT U t)
      volume a t := by
    apply hfull.mono_set
    rw [Set.uIcc_of_le hat, Set.uIcc_of_le ht]
    exact Set.Icc_subset_Icc_left ha
  let X : ℝ := x + c * t
  have heval := wholeLineBUC_intervalIntegrable_eval hbase X
  apply heval.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (Measure.ae_ne volume t)] with s hs hne
  rw [Set.uIoc_of_le hat] at hs
  have hlag : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
  unfold wholeLineCauchyValueBUCIntegrand
  have htotal : wholeLineCauchyHeatBUCTotal (t - s)
        (wholeLineCauchyReactionSourceTrajectory p hM hT U s) =
      wholeLineCauchyHeatBUC (t - s) hlag
        (wholeLineCauchyReactionSourceTrajectory p hM hT U s) := by
    simp [wholeLineCauchyHeatBUCTotal, hlag]
  rw [htotal, wholeLineCauchyHeatBUC_apply]
  unfold movingFrameHeatOp wholeLineCauchyCoMovingReactionSource
  rw [show X = (x + c * (t - s)) + c * s by dsimp [X]; ring]
  exact wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    (t - s) (c * s)
      (wholeLineCauchyReactionSourceTrajectory p hM hT U s).1
      (x + c * (t - s))
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
open Chemotaxis

theorem solution
    (p : CMParams) {M T a q c d x : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (ha : 0 < a) (hq : 0 < q) (haq : a + q ≤ T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M) :
    let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let za : Set.Icc (0 : ℝ) T :=
      ⟨a, ha.le, (le_add_of_nonneg_right hq.le).trans haq⟩
    let zaq : Set.Icc (0 : ℝ) T :=
      ⟨a + q, (add_pos ha hq).le, haq⟩
    spatialDifferenceQuotient d
        (fun y => (U zaq).1 (y + c * (a + q))) x =
      movingFrameHeatOp c q
        (spatialDifferenceQuotient d
          (fun y => (U za).1 (y + c * a))) x +
      (-p.χ) * (∫ s in a..(a + q),
        movingFrameHeatGradOp c (a + q - s)
          (spatialDifferenceQuotient d
            (wholeLineCauchyCoMovingFluxSource p c hM hT U s)) x) +
      ∫ s in a..(a + q),
        movingFrameHeatOp c (a + q - s)
          (spatialDifferenceQuotient d
            (wholeLineCauchyCoMovingReactionSource p c hM hT U s)) x := by
  dsimp only
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let za : Set.Icc (0 : ℝ) T :=
    ⟨a, ha.le, (le_add_of_nonneg_right hq.le).trans haq⟩
  let zaq : Set.Icc (0 : ℝ) T :=
    ⟨a + q, (add_pos ha hq).le, haq⟩
  let H₀ : ℝ → ℝ := fun y =>
    movingFrameHeatOp c q
      (fun z => (U za).1 (z + c * a)) y
  let G : ℝ → ℝ → ℝ := fun s y =>
    movingFrameHeatGradOp c (a + q - s)
      (wholeLineCauchyCoMovingFluxSource p c hM hT U s) y
  let Q : ℝ → ℝ → ℝ := fun s y =>
    movingFrameHeatOp c (a + q - s)
      (wholeLineCauchyCoMovingReactionSource p c hM hT U s) y
  have hrestart (y : ℝ) :
      (U zaq).1 (y + c * (a + q)) =
        H₀ y + (-p.χ) * (∫ s in a..(a + q), G s y) +
          ∫ s in a..(a + q), Q s y := by
    simpa [U, za, zaq, H₀, G, Q] using
      wholeLineCauchyBUCMildFixedPoint_coMoving_restart_identity
        p hM hT u₀ hsmall ha hq haq hstrip (c := c) (x := y)
  have hhom : spatialDifferenceQuotient d H₀ x =
      movingFrameHeatOp c q
        (spatialDifferenceQuotient d
          (fun y => (U za).1 (y + c * a))) x := by
    let ustart : WholeLineBUC := wholeLineBUCTranslate (c * a) (U za)
    exact spatialDifferenceQuotient_movingFrameHeatOp
              hq c d ustart x
  have hGx : IntervalIntegrable (fun s => G s x) volume a (a + q) := by
    simpa [G] using
      wholeLineCauchyCoMovingGradientIntegrand_intervalIntegrable
        p hM hT ha.le (le_add_of_nonneg_right hq.le) U x
  have hGxd : IntervalIntegrable (fun s => G s (x + d)) volume a (a + q) := by
    simpa [G] using
      wholeLineCauchyCoMovingGradientIntegrand_intervalIntegrable
        p hM hT ha.le (le_add_of_nonneg_right hq.le) U (x + d)
  have hGdq₀ := spatialDifferenceQuotient_intervalIntegral hGx hGxd
  have hGcomm :
      (∫ s in a..(a + q), spatialDifferenceQuotient d (G s) x) =
        ∫ s in a..(a + q),
          movingFrameHeatGradOp c (a + q - s)
            (spatialDifferenceQuotient d
              (wholeLineCauchyCoMovingFluxSource p c hM hT U s)) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (a + q)] with s hne hs
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hq.le)] at hs
    have hlag : 0 < a + q - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    let Fs : WholeLineBUC :=
      wholeLineCauchyCoMovingFluxSourceBUC p c hM hT U s
    exact spatialDifferenceQuotient_movingFrameHeatGradOp
              hlag c d Fs x
  have hGdq : spatialDifferenceQuotient d
        (fun y => ∫ s in a..(a + q), G s y) x =
      ∫ s in a..(a + q),
        movingFrameHeatGradOp c (a + q - s)
          (spatialDifferenceQuotient d
            (wholeLineCauchyCoMovingFluxSource p c hM hT U s)) x := by
    exact hGdq₀.trans hGcomm
  have hQx : IntervalIntegrable (fun s => Q s x) volume a (a + q) := by
    simpa [Q] using
      wholeLineCauchyCoMovingValueIntegrand_intervalIntegrable
        p hM hT ha.le (le_add_of_nonneg_right hq.le) U x
  have hQxd : IntervalIntegrable (fun s => Q s (x + d)) volume a (a + q) := by
    simpa [Q] using
      wholeLineCauchyCoMovingValueIntegrand_intervalIntegrable
        p hM hT ha.le (le_add_of_nonneg_right hq.le) U (x + d)
  have hQdq₀ := spatialDifferenceQuotient_intervalIntegral hQx hQxd
  have hQcomm :
      (∫ s in a..(a + q), spatialDifferenceQuotient d (Q s) x) =
        ∫ s in a..(a + q),
          movingFrameHeatOp c (a + q - s)
            (spatialDifferenceQuotient d
              (wholeLineCauchyCoMovingReactionSource p c hM hT U s)) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (a + q)] with s hne hs
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hq.le)] at hs
    have hlag : 0 < a + q - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    let Rs : WholeLineBUC :=
      wholeLineCauchyCoMovingReactionSourceBUC p c hM hT U s
    exact spatialDifferenceQuotient_movingFrameHeatOp
              hlag c d Rs x
  have hQdq : spatialDifferenceQuotient d
        (fun y => ∫ s in a..(a + q), Q s y) x =
      ∫ s in a..(a + q),
        movingFrameHeatOp c (a + q - s)
          (spatialDifferenceQuotient d
            (wholeLineCauchyCoMovingReactionSource p c hM hT U s)) x := by
    exact hQdq₀.trans hQcomm
  calc
    spatialDifferenceQuotient d
        (fun y => (U zaq).1 (y + c * (a + q))) x =
      spatialDifferenceQuotient d
        (fun y => H₀ y + (-p.χ) * (∫ s in a..(a + q), G s y) +
          ∫ s in a..(a + q), Q s y) x := by
        congr 1
        funext y
        exact hrestart y
    _ = spatialDifferenceQuotient d H₀ x +
        (-p.χ) * spatialDifferenceQuotient d
          (fun y => ∫ s in a..(a + q), G s y) x +
        spatialDifferenceQuotient d
          (fun y => ∫ s in a..(a + q), Q s y) x := by
      unfold spatialDifferenceQuotient
      ring
    _ = _ := by rw [hhom, hGdq, hQdq]
