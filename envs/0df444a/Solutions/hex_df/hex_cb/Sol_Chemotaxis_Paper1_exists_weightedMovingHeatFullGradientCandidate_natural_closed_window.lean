-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_weightedMovingHeatFullGradientCandidate_natural_closed_window
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:44:25.890769+00:00
-- url     : https://prove2.me/submissions/30f448e0-31e4-48c0-84a5-9bd787ed8d42

import Definitions.hex_26.hex_4c.Def_Chemotaxis_Paper1_WholeLineCauchySemigroupRestart
import Definitions.hex_6d.hex_4c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderNatural
import Definitions.hex_88.hex_5c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2History
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Definitions.hex_62.hex_51.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTimeClosure
import Mathlib
import Theorems.hex_75.hex_52.Thm_Chemotaxis_Paper1_weightedMovingHeatFullGenerator_local_integrable_bound
import Theorems.hex_6e.hex_93.Thm_Chemotaxis_Paper1_weightedMovingHeatGradientEta_history_local_prod_integrable
import Theorems.hex_07.hex_03.Thm_Chemotaxis_Paper1_weightedMovingHeatL2Gradient_duhamel_sub_norm_le_sqrt
import Theorems.hex_52.hex_2e.Thm_Chemotaxis_Paper1_weightedMovingHeatSlopeErrorSchurData_toCLM_eq
import Theorems.hex_2e.hex_18.Thm_Chemotaxis_Paper1_weightedMovingHeatValueHistory_hasDerivAt_of_exp_raw_window_l2

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real
open scoped ENNReal
noncomputable section
/-- Power-integral form of the heat-kernel `L^p` norm. -/
theorem heatKernel_Lp_power_integral_eq {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ∫ x : ℝ, |heatKernel t x| ^ p =
      (1 / Real.sqrt (4 * Real.pi * t)) ^ p *
        Real.sqrt (Real.pi / (p / (4 * t))) := by
  have hcoeff_nonneg : 0 ≤ 1 / Real.sqrt (4 * Real.pi * t) := by
    positivity
  have hb : 0 < p / (4 * t) := by
    positivity
  unfold heatKernel
  rw [show
      (fun x : ℝ =>
          |1 / Real.sqrt (4 * Real.pi * t) *
              Real.exp (-x ^ 2 / (4 * t))| ^ p) =
        fun x : ℝ =>
          (1 / Real.sqrt (4 * Real.pi * t)) ^ p *
            Real.exp (-(p / (4 * t)) * x ^ 2) by
      ext x
      rw [abs_mul, abs_of_nonneg hcoeff_nonneg,
        abs_of_nonneg (Real.exp_nonneg _)]
      rw [Real.mul_rpow hcoeff_nonneg (Real.exp_nonneg _)]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      field_simp [ne_of_gt ht]]
  rw [MeasureTheory.integral_const_mul, integral_gaussian (p / (4 * t))]
/-- Closed-form finite `L^p` norm of the heat kernel on `ℝ`. -/
theorem heatKernel_Lp_norm_eq {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    (∫ x : ℝ, |heatKernel t x| ^ p) ^ (1 / p) =
      heatKernelLpNormClosedForm t p := by
  rw [heatKernel_Lp_power_integral_eq ht hp]
  rfl
theorem heatKernel_Lp_norm_eq_norm {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    (∫ x : ℝ, ‖heatKernel t x‖ ^ p) ^ (1 / p) =
      heatKernelLpNormClosedForm t p := by
  simpa [Real.norm_eq_abs] using heatKernel_Lp_norm_eq ht hp
theorem heatKernel_translated_Lp_norm_eq {t p : ℝ} (ht : 0 < t)
    (hp : 0 < p) (x : ℝ) :
    (∫ y : ℝ, ‖heatKernel t (x - y)‖ ^ p) ^ (1 / p) =
      heatKernelLpNormClosedForm t p := by
  have hkey :
      (fun y : ℝ => ‖heatKernel t (x - y)‖ ^ p) =
        fun y : ℝ => (fun z : ℝ => ‖heatKernel t z‖ ^ p) (y + (-x)) := by
    ext y
    rw [show x - y = -(y + (-x)) by ring, heatKernel_neg]
  rw [hkey]
  have hshift :
      ∫ y : ℝ, (fun z : ℝ => ‖heatKernel t z‖ ^ p) (y + (-x)) =
        ∫ z : ℝ, ‖heatKernel t z‖ ^ p := by
    simpa using
      (integral_add_right_eq_self
        (fun z : ℝ => ‖heatKernel t z‖ ^ p) (-x))
  rw [hshift]
  exact heatKernel_Lp_norm_eq_norm ht hp
end
end Chemotaxis.PDE
end

section
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real
open scoped ENNReal
noncomputable section
open Chemotaxis.IntervalDomain
/-- Hölder endpoint of the heat-semigroup smoothing estimate. -/
theorem heatSemigroup_Lp_Linfty_smoothing_abs
    {f : ℝ → ℝ} {t p r : ℝ} (ht : 0 < t)
    (hrp : r.HolderConjugate p) (x : ℝ)
    (hf_mem : MeasureTheory.MemLp f (ENNReal.ofReal p) MeasureTheory.volume) :
    |heatSemigroup t f x| ≤
      heatKernelLpNormClosedForm t r *
        (∫ y : ℝ, ‖f y‖ ^ p) ^ (1 / p) := by
  have hkernel_mem :
      MeasureTheory.MemLp (fun y : ℝ => heatKernel t (x - y))
        (ENNReal.ofReal r) MeasureTheory.volume :=
    heatKernel_translated_memLp ht hrp.pos x
  have hholder :
      ∫ y : ℝ, ‖heatKernel t (x - y)‖ * ‖f y‖ ≤
        (∫ y : ℝ, ‖heatKernel t (x - y)‖ ^ r) ^ (1 / r) *
          (∫ y : ℝ, ‖f y‖ ^ p) ^ (1 / p) :=
    MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      (μ := MeasureTheory.volume)
      (f := fun y : ℝ => heatKernel t (x - y)) (g := f)
      hrp hkernel_mem hf_mem
  unfold heatSemigroup
  calc
    |∫ y : ℝ, heatKernel t (x - y) * f y|
        = ‖∫ y : ℝ, heatKernel t (x - y) * f y‖ := by
          rw [Real.norm_eq_abs]
    _ ≤ ∫ y : ℝ, ‖heatKernel t (x - y) * f y‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y : ℝ, ‖heatKernel t (x - y)‖ * ‖f y‖ := by
        congr 1
        ext y
        rw [norm_mul]
    _ ≤ (∫ y : ℝ, ‖heatKernel t (x - y)‖ ^ r) ^ (1 / r) *
          (∫ y : ℝ, ‖f y‖ ^ p) ^ (1 / p) :=
        hholder
    _ = heatKernelLpNormClosedForm t r *
          (∫ y : ℝ, ‖f y‖ ^ p) ^ (1 / p) := by
        rw [heatKernel_translated_Lp_norm_eq ht hrp.pos x]
end
end Chemotaxis.PDE
end

section
open Filter MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The native Bochner estimate for a whole-line `L²` Duhamel history. -/
theorem wholeLineRealL2_intervalIntegral_norm_le
    {a b : ℝ} (hab : a ≤ b) {Z : ℝ → WholeLineRealL2} :
    ‖∫ s in a..b, Z s‖ ≤ ∫ s in a..b, ‖Z s‖ := by
  exact intervalIntegral.norm_integral_le_integral_norm hab
/-- A pointwise scalar majorant for the `L²` norm controls the Bochner
Duhamel history.  All integrability hypotheses are explicit, so this lemma
cannot silently use Mathlib's convention that a non-integrable integral is
zero. -/
theorem wholeLineRealL2_intervalIntegral_norm_le_of_majorant
    {a b : ℝ} (hab : a ≤ b) {Z : ℝ → WholeLineRealL2} {g : ℝ → ℝ}
    (hZ : IntervalIntegrable Z volume a b)
    (hg : IntervalIntegrable g volume a b)
    (hmajor : ∀ s ∈ Set.Icc a b, ‖Z s‖ ≤ g s) :
    ‖∫ s in a..b, Z s‖ ≤ ∫ s in a..b, g s := by
  calc
    ‖∫ s in a..b, Z s‖ ≤ ∫ s in a..b, ‖Z s‖ :=
      wholeLineRealL2_intervalIntegral_norm_le hab
    _ ≤ ∫ s in a..b, g s :=
      intervalIntegral.integral_mono_on hab hZ.norm hg hmajor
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
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- Spatial differentiation of the pure-drift heat orbit. -/
theorem wholeLineDriftHeatOp_spatial_hasDerivAt_of_bounded
    {d t x C : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hf_meas : AEStronglyMeasurable f volume)
    (hf : ∀ y, |f y| ≤ C) :
    HasDerivAt (fun z : ℝ => wholeLineDriftHeatOp d t f z)
      (wholeLineDriftHeatGradOp d t f x) x := by
  have hbase := wholeLineCauchyHeatOp_hasDerivAt
    ht hf_meas hf (x := x + d * t)
  have hinner : HasDerivAt (fun z : ℝ => z + d * t) 1 x := by
    simpa using (hasDerivAt_id x).add_const (d * t)
  have hcomp := hbase.comp x hinner
  have hscaled := hcomp.const_mul (Real.exp t)
  simpa [wholeLineDriftHeatOp, wholeLineCauchyMovingHeatOp,
    wholeLineDriftHeatGradOp] using hscaled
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
/-- The translated Markov kernels compose with addition of the two positive
times.  The drift translation is additive, so this is exactly the ordinary
Gaussian convolution identity. -/
theorem weightedMovingHeatMarkovKernel_convolution_add
    {eta c r q x z : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (∫ y : ℝ,
        weightedMovingHeatMarkovKernel eta c r x y *
          weightedMovingHeatMarkovKernel eta c q y z) =
      weightedMovingHeatMarkovKernel eta c (r + q) x z := by
  unfold weightedMovingHeatMarkovKernel
  rw [show (fun y : ℝ =>
      heatKernel r (x + (c - 2 * eta) * r - y) *
        heatKernel q (y + (c - 2 * eta) * q - z)) =
      fun y : ℝ =>
        heatKernel r ((x + (c - 2 * eta) * r) - y) *
          heatKernel q (y - (z - (c - 2 * eta) * q)) by
    funext y
    congr 2; ring]
  rw [heatKernel_convolution_add hr hq]
  congr 1
  ring
/-- The double kernel occurring in the positive-time composition is
absolutely integrable for every `L²` datum.  This is the Fubini input that
lets the concrete kernel identity descend to `WholeLineRealL2`. -/
theorem weightedMovingHeatMarkovKernel_comp_integrable
    {eta c r q x : ℝ} (hr : 0 < r) (hq : 0 < q)
    (Z : WholeLineRealL2) :
    Integrable
      (fun p : ℝ × ℝ =>
        weightedMovingHeatMarkovKernel eta c r x p.1 *
          weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2)
      (volume.prod volume) := by
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatMarkovKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  have hJmeas : AEStronglyMeasurable J (volume.prod volume) := by
    apply Measurable.aestronglyMeasurable
    dsimp [J]
    exact (((weightedMovingHeatMarkovKernel_measurable eta c r).comp
        (measurable_const.prodMk measurable_fst)).mul
      ((weightedMovingHeatMarkovKernel_measurable eta c q).comp
        (measurable_fst.prodMk measurable_snd))).mul
      ((Lp.stronglyMeasurable Z).measurable.comp measurable_snd)
  have hsum : 0 < r + q := add_pos hr hq
  have hsections : ∀ z : ℝ, Integrable (fun y : ℝ => J (y, z)) := by
    intro z
    have hbound : ∀ y : ℝ,
        |weightedMovingHeatMarkovKernel eta c q y z * Z z| ≤
          (1 / Real.sqrt (4 * Real.pi * q)) * |Z z| := by
      intro y
      rw [abs_mul, abs_of_nonneg
        (weightedMovingHeatMarkovKernel_nonneg hq eta c y z)]
      exact mul_le_mul_of_nonneg_right
        (by
          unfold weightedMovingHeatMarkovKernel
          exact heatKernel_pointwise_bound hq _)
        (abs_nonneg _)
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ =>
          weightedMovingHeatMarkovKernel eta c q y z * Z z) volume := by
      apply Measurable.aestronglyMeasurable
      exact ((weightedMovingHeatMarkovKernel_measurable eta c q).comp
        (measurable_id.prodMk measurable_const)).mul measurable_const
    simpa [J, mul_assoc] using
      (weightedMovingHeatMarkovKernel_row_integrable hr eta c x).mul_bdd
        hmeas (by
          simpa [Real.norm_eq_abs] using
            (Filter.Eventually.of_forall hbound))
  have hnorm_sections :
      (fun z : ℝ => ∫ y : ℝ, ‖J (y, z)‖) =
        fun z : ℝ =>
          ‖weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z‖ := by
    funext z
    calc
      (∫ y : ℝ, ‖J (y, z)‖) =
          |Z z| *
            (∫ y : ℝ,
              weightedMovingHeatMarkovKernel eta c r x y *
                weightedMovingHeatMarkovKernel eta c q y z) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        rw [Real.norm_eq_abs]
        dsimp [J]
        rw [abs_mul, abs_mul,
          abs_of_nonneg
            (weightedMovingHeatMarkovKernel_nonneg hr eta c x y),
          abs_of_nonneg
            (weightedMovingHeatMarkovKernel_nonneg hq eta c y z)]
        ring
      _ = |Z z| *
          weightedMovingHeatMarkovKernel eta c (r + q) x z := by
        rw [weightedMovingHeatMarkovKernel_convolution_add hr hq]
      _ = ‖weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z‖ := by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg
            (weightedMovingHeatMarkovKernel_nonneg hsum eta c x z)]
        ring
  refine (integrable_prod_iff' hJmeas).2
    ⟨Filter.Eventually.of_forall hsections, ?_⟩
  rw [hnorm_sections]
  exact (weightedMovingHeatMarkovKernel_mul_integrable hsum x Z).norm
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
theorem weightedMovingHeatGeneratorMass_le_bound
    {eta c t : ℝ} (ht : 0 < t) :
    weightedMovingHeatGeneratorMass eta c t ≤
      weightedMovingHeatGeneratorMassBound eta c t := by
  let H2 : ℝ → ℝ := fun z =>
    |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z|
  let H1 : ℝ → ℝ := fun z =>
    |deriv (fun w : ℝ => heatKernel t w) z|
  let H0 : ℝ → ℝ := fun z => heatKernel t z
  let G : ℝ → ℝ := fun z =>
    weightedMovingHeatGrowth eta c t *
      (H2 z + |c - 2 * eta| * H1 z +
        |eta ^ 2 - c * eta| * H0 z)
  have hGint : Integrable G volume := by
    have h2 :=
      Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integrable ht
    have h1 := heatKernel_deriv_abs_integrable ht
    have h0 := heatKernel_integrable ht
    dsimp only [G, H2, H1, H0]
    exact ((h2.add (h1.const_mul |c - 2 * eta|)).add
      (h0.const_mul |eta ^ 2 - c * eta|)).const_mul
        (weightedMovingHeatGrowth eta c t)
  have hbaseInt := weightedMovingHeatGeneratorBase_abs_integrable
    (eta := eta) (c := c) ht
  have hpoint : ∀ z,
      |weightedMovingHeatGeneratorBase eta c t z| ≤ G z := by
    intro z
    have hg : 0 ≤ weightedMovingHeatGrowth eta c t := Real.exp_nonneg _
    have hk : 0 ≤ heatKernel t z := heatKernel_nonneg ht z
    unfold weightedMovingHeatGeneratorBase
    rw [abs_mul, abs_of_nonneg hg]
    dsimp only [G, H2, H1, H0]
    apply mul_le_mul_of_nonneg_left _ hg
    calc
      |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z +
          (c - 2 * eta) * deriv (fun w : ℝ => heatKernel t w) z +
          (eta ^ 2 - c * eta) * heatKernel t z| ≤
          |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z| +
            |(c - 2 * eta) * deriv (fun w : ℝ => heatKernel t w) z| +
            |(eta ^ 2 - c * eta) * heatKernel t z| := by
        exact (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      _ = |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z| +
            |c - 2 * eta| * |deriv (fun w : ℝ => heatKernel t w) z| +
            |eta ^ 2 - c * eta| * heatKernel t z := by
        rw [abs_mul, abs_mul, abs_of_nonneg hk]
  have hmono : weightedMovingHeatGeneratorMass eta c t ≤ ∫ z : ℝ, G z := by
    unfold weightedMovingHeatGeneratorMass
    exact integral_mono hbaseInt hGint hpoint
  have h2int : Integrable H2 volume :=
    Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integrable ht
  have h1int : Integrable H1 volume := heatKernel_deriv_abs_integrable ht
  have h0int : Integrable H0 volume := heatKernel_integrable ht
  have hG_eval :
      (∫ z : ℝ, G z) = weightedMovingHeatGrowth eta c t *
        ((∫ z : ℝ, H2 z) +
          |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi * t)) +
          |eta ^ 2 - c * eta|) := by
    have hadd12 :
        (∫ z : ℝ, H2 z + |c - 2 * eta| * H1 z) =
          (∫ z : ℝ, H2 z) +
            ∫ z : ℝ, |c - 2 * eta| * H1 z :=
      integral_add h2int (h1int.const_mul |c - 2 * eta|)
    have hadd120 :
        (∫ z : ℝ,
            (H2 z + |c - 2 * eta| * H1 z) +
              |eta ^ 2 - c * eta| * H0 z) =
          (∫ z : ℝ, H2 z + |c - 2 * eta| * H1 z) +
            ∫ z : ℝ, |eta ^ 2 - c * eta| * H0 z :=
      integral_add (h2int.add (h1int.const_mul |c - 2 * eta|))
        (h0int.const_mul |eta ^ 2 - c * eta|)
    dsimp only [G]
    rw [integral_const_mul]
    rw [hadd120, hadd12]
    rw [integral_const_mul, integral_const_mul,
      heatKernel_deriv_abs_integral ht,
      heatKernel_integral_eq_one ht, mul_one]
  rw [hG_eval] at hmono
  unfold weightedMovingHeatGeneratorMassBound
  refine hmono.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have h2bound :=
    Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integral_le ht
  linarith
theorem weightedMovingHeatGeneratorL2CLM_norm_le
    {eta c t : ℝ} (ht : 0 < t) :
    ‖weightedMovingHeatGeneratorL2CLM eta c t ht‖ ≤
      weightedMovingHeatGeneratorMass eta c t :=
  (weightedMovingHeatGeneratorSchurData eta c t ht).toCLM_norm_le
/-- On `(0,h]`, the inverse square-root singularity is dominated by the
inverse-time singularity with coefficient `sqrt h`. -/
theorem rpow_neg_half_le_sqrt_mul_rpow_neg_one
    {r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    r ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt h * r ^ (-(1 : ℝ)) := by
  have hr0 : 0 ≤ r := hr.le
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hsqrt : Real.sqrt r ≤ Real.sqrt h := Real.sqrt_le_sqrt hrh
  have hinv0 : 0 ≤ r ^ (-(1 : ℝ)) := Real.rpow_nonneg hr0 _
  have hfactor :
      r ^ (-(1 / 2 : ℝ)) =
        Real.sqrt r * r ^ (-(1 : ℝ)) := by
    calc
      r ^ (-(1 / 2 : ℝ)) =
          r ^ ((1 / 2 : ℝ) + (-(1 : ℝ))) := by congr 1; ring
      _ = r ^ (1 / 2 : ℝ) * r ^ (-(1 : ℝ)) := by
        rw [Real.rpow_add hr]
      _ = Real.sqrt r * r ^ (-(1 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
  rw [hfactor]
  exact mul_le_mul_of_nonneg_right hsqrt hinv0
/-- On `(0,h]`, a constant is dominated by `h / r`. -/
theorem one_le_mul_rpow_neg_one
    {r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    1 ≤ h * r ^ (-(1 : ℝ)) := by
  rw [Real.rpow_neg_one]
  exact (le_div_iff₀ hr).2 (by simpa using hrh)
theorem weightedMovingHeatGeneratorHorizonConst_nonneg
    {eta c h : ℝ} (hh : 0 ≤ h) :
    0 ≤ weightedMovingHeatGeneratorHorizonConst eta c h := by
  unfold weightedMovingHeatGeneratorHorizonConst
  positivity
/-- The explicit generator mass majorant has the native analytic-semigroup
`r⁻¹` bound on every finite window `(0,h]`. -/
theorem weightedMovingHeatGeneratorMassBound_le_horizon
    {eta c r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    weightedMovingHeatGeneratorMassBound eta c r ≤
      weightedMovingHeatGeneratorHorizonConst eta c h *
        r ^ (-(1 : ℝ)) := by
  have hr0 : 0 ≤ r := hr.le
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hlambda :
      (eta ^ 2 - c * eta) * r ≤ |eta ^ 2 - c * eta| * h := by
    calc
      (eta ^ 2 - c * eta) * r ≤ |eta ^ 2 - c * eta| * r :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hr0
      _ ≤ |eta ^ 2 - c * eta| * h :=
        mul_le_mul_of_nonneg_left hrh (abs_nonneg _)
  have hgrowth :
      weightedMovingHeatGrowth eta c r ≤
        Real.exp (|eta ^ 2 - c * eta| * h) := by
    unfold weightedMovingHeatGrowth
    exact Real.exp_le_exp.mpr hlambda
  have hhalf := rpow_neg_half_le_sqrt_mul_rpow_neg_one hr hrh
  have hone := one_le_mul_rpow_neg_one hr hrh
  have hgradCoeff :
      0 ≤ |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) := by
    positivity
  have hzeroCoeff : 0 ≤ |eta ^ 2 - c * eta| := abs_nonneg _
  have hgrad := mul_le_mul_of_nonneg_left hhalf hgradCoeff
  have hgrad' :
      |c - 2 * eta| *
          ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) ≤
        (|c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi))) *
          (Real.sqrt h * r ^ (-(1 : ℝ))) := by
    simpa only [mul_assoc] using hgrad
  have hzero := mul_le_mul_of_nonneg_left hone hzeroCoeff
  have hzero' :
      |eta ^ 2 - c * eta| ≤
        |eta ^ 2 - c * eta| * (h * r ^ (-(1 : ℝ))) := by
    simpa only [mul_one] using hzero
  have hbracket :
      (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
          |c - 2 * eta| *
            ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
          |eta ^ 2 - c * eta| ≤
        ((5 * Real.sqrt 2 / 2) +
            |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
            |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ)) := by
    calc
      (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta| ≤
          (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            (|c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi))) *
              (Real.sqrt h * r ^ (-(1 : ℝ))) +
            |eta ^ 2 - c * eta| *
              (h * r ^ (-(1 : ℝ))) := by
        exact add_le_add (add_le_add le_rfl hgrad') hzero'
      _ = ((5 * Real.sqrt 2 / 2) +
            |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
            |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ)) := by ring
  have hraw0 :
      0 ≤ (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
          |c - 2 * eta| *
            ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
          |eta ^ 2 - c * eta| := by
    positivity
  unfold weightedMovingHeatGeneratorMassBound
  rw [two_div_sqrt_four_pi_mul_eq_rpow_cauchy hr]
  calc
    weightedMovingHeatGrowth eta c r *
          ((5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta|) ≤
        Real.exp (|eta ^ 2 - c * eta| * h) *
          ((5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta|) :=
      mul_le_mul_of_nonneg_right hgrowth hraw0
    _ ≤ Real.exp (|eta ^ 2 - c * eta| * h) *
          (((5 * Real.sqrt 2 / 2) +
              |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
              |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hbracket (Real.exp_nonneg _)
    _ = weightedMovingHeatGeneratorHorizonConst eta c h *
          r ^ (-(1 : ℝ)) := by
      unfold weightedMovingHeatGeneratorHorizonConst
      ring
/-- Native `r⁻¹` operator-norm input for the abstract generator-cancellation
lemma, now discharged by the concrete conjugated Gaussian kernel. -/
theorem weightedMovingHeatGeneratorL2CLM_norm_le_horizon
    {eta c r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    ‖weightedMovingHeatGeneratorL2CLM eta c r hr‖ ≤
      weightedMovingHeatGeneratorHorizonConst eta c h *
        r ^ (-(1 : ℝ)) := by
  exact (weightedMovingHeatGeneratorL2CLM_norm_le hr).trans
    ((weightedMovingHeatGeneratorMass_le_bound hr).trans
      (weightedMovingHeatGeneratorMassBound_le_horizon hr hrh))
theorem weightedMovingHeatL2Generator_of_pos
    {eta c r : ℝ} (hr : 0 < r) :
    weightedMovingHeatL2Generator eta c r =
      weightedMovingHeatGeneratorL2CLM eta c r hr := by
  simp only [weightedMovingHeatL2Generator, dif_pos hr]
/-- Directly packaged `hA` input for
`generator_holder_remainder_pointwise` and its integral corollaries. -/
theorem weightedMovingHeatL2Generator_norm_le_horizon
    (eta c h : ℝ) :
    ∀ r ∈ Ioc (0 : ℝ) h,
      ‖weightedMovingHeatL2Generator eta c r‖ ≤
        weightedMovingHeatGeneratorHorizonConst eta c h *
          r ^ (-(1 : ℝ)) := by
  intro r hr
  rw [weightedMovingHeatL2Generator_of_pos hr.1]
  exact weightedMovingHeatGeneratorL2CLM_norm_le_horizon hr.1 hr.2
/-- First spatial Gaussian derivatives respect heat-kernel convolution. -/
theorem deriv_heatKernel_convolution_add
    {r q X A : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (∫ y : ℝ,
        deriv (fun z : ℝ => heatKernel r z) (X - y) *
          heatKernel q (y - A)) =
      deriv (fun z : ℝ => heatKernel (r + q) z) (X - A) := by
  let f : ℝ → ℝ := fun y => heatKernel q (y - A)
  let M : ℝ := 1 / Real.sqrt (4 * Real.pi * q)
  have hfmeas : AEStronglyMeasurable f volume := by
    dsimp [f]
    exact (heatKernel_continuous hq).comp
      (continuous_id.sub continuous_const) |>.aestronglyMeasurable
  have hfbound : ∀ y, |f y| ≤ M := by
    intro y
    dsimp [f, M]
    rw [abs_of_nonneg (heatKernel_nonneg hq _)]
    exact heatKernel_pointwise_bound hq _
  have hdiff := Chemotaxis.Paper1.ConvLeibniz.heatConvolution_space_deriv
    (f := f) (t := r) (x := X) (M := M) hr hfmeas hfbound
  have hfun : (fun z : ℝ => heatSemigroup r f z) =
      fun z : ℝ => heatKernel (r + q) (z - A) := by
    funext z
    unfold heatSemigroup
    dsimp [f]
    exact heatKernel_convolution_add
      (t := r) (s := q) (x := z) (z := A) hr hq
  calc
    (∫ y : ℝ,
        deriv (fun z : ℝ => heatKernel r z) (X - y) *
          heatKernel q (y - A)) =
        deriv (fun z : ℝ => heatSemigroup r f z) X := by
      rw [hdiff.deriv]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [f]
      rw [deriv_heatKernel_translated_left hr X y,
        deriv_heatKernel hr (X - y)]
    _ = deriv (fun z : ℝ => heatKernel (r + q) (z - A)) X := by
      rw [hfun]
    _ = deriv (fun z : ℝ => heatKernel (r + q) z) (X - A) := by
      rw [deriv_heatKernel_translated_left (add_pos hr hq) X A,
        deriv_heatKernel (add_pos hr hq) (X - A)]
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
/-- The norm of an `L²` class is the square integral of any real pointwise
representative. -/
theorem wholeLineRealL2_norm_sq_eq_integral_sq_of_aeEq
    (Z : WholeLineRealL2) {f : ℝ → ℝ}
    (hrep : ((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f) :
    ‖Z‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq Z Z hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [pow_two] using hinner.symm
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- Kernel representative of the `L²` heat-gradient lift. -/
theorem weightedMovingHeatGradientL2CLM_kernel_coe_ae
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    (((weightedMovingHeatGradientL2CLM eta c t ht) Z : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ y : ℝ,
        weightedMovingHeatGradientKernel eta c t x y * Z y := by
  exact (weightedMovingHeatGradientSchurData eta c t ht).toL2Fun_coe_ae Z
/-- The `L²` lift has exactly the scalar heat-gradient representative. -/
theorem weightedMovingHeatGradientL2CLM_coe_ae
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    (((weightedMovingHeatGradientL2CLM eta c t ht) Z : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume]
      weightedMovingHeatGradientEta eta c t (Z : ℝ → ℝ) := by
  have hrep := weightedMovingHeatGradientL2CLM_kernel_coe_ae
    (eta := eta) (c := c) ht Z
  filter_upwards [hrep] with x hx
  rw [hx]
  unfold weightedMovingHeatGradientKernel weightedMovingHeatGradientEta
  rw [show (fun y : ℝ => weightedMovingHeatGrowth eta c t *
      deriv (fun z : ℝ => heatKernel t z)
        (x + (c - 2 * eta) * t - y) * Z y) =
      fun y => weightedMovingHeatGrowth eta c t *
        (deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y) * Z y) by
    funext y
    ring]
  rw [integral_const_mul]
/-- Pointwise sharp `L²` smoothing estimate. -/
theorem weightedMovingHeatGradientL2CLM_apply_norm_le
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    ‖(weightedMovingHeatGradientL2CLM eta c t ht) Z‖ ≤
      (weightedMovingHeatGrowth eta c t /
        Real.sqrt (Real.pi * t)) * ‖Z‖ := by
  exact (weightedMovingHeatGradientSchurData eta c t ht).toL2Fun_norm_le Z
/-- The signed first-derivative kernel composes with a later heat step by
addition of the two positive times. -/
theorem weightedMovingHeatGradientKernel_convolution_add
    {eta c r q x z : ℝ} (hr : 0 < r) (hq : 0 < q) :
    weightedMovingHeatGrowth eta c q *
        (∫ y : ℝ,
          weightedMovingHeatGradientKernel eta c r x y *
            weightedMovingHeatMarkovKernel eta c q y z) =
      weightedMovingHeatGradientKernel eta c (r + q) x z := by
  let d : ℝ := c - 2 * eta
  let X : ℝ := x + d * r
  let A : ℝ := z - d * q
  unfold weightedMovingHeatGradientKernel weightedMovingHeatMarkovKernel
  rw [show (fun y : ℝ =>
      weightedMovingHeatGrowth eta c r *
          deriv (fun w : ℝ => heatKernel r w)
            (x + (c - 2 * eta) * r - y) *
        heatKernel q (y + (c - 2 * eta) * q - z)) =
      fun y => weightedMovingHeatGrowth eta c r *
        (deriv (fun w : ℝ => heatKernel r w) (X - y) *
          heatKernel q (y - A)) by
    funext y
    dsimp [X, A, d]
    ring_nf]
  rw [integral_const_mul,
    deriv_heatKernel_convolution_add (r := r) (q := q)
      (X := X) (A := A) hr hq]
  have hgrowth : weightedMovingHeatGrowth eta c q *
      weightedMovingHeatGrowth eta c r =
      weightedMovingHeatGrowth eta c (r + q) := by
    unfold weightedMovingHeatGrowth
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, hgrowth]
  congr 1
  dsimp [X, A, d]
  ring_nf
/-- Absolute integrability of the heat-gradient/heat double kernel against
an arbitrary `L²` datum.  This is the Fubini input for semigroup
composition. -/
theorem weightedMovingHeatGradientKernel_comp_integrable
    {eta c r q x : ℝ} (hr : 0 < r) (hq : 0 < q)
    (Z : WholeLineRealL2) :
    Integrable
      (fun p : ℝ × ℝ =>
        weightedMovingHeatGradientKernel eta c r x p.1 *
          weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2)
      (volume.prod volume) := by
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatGradientKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  let K : ℝ :=
    (∫ z : ℝ,
        weightedMovingHeatMarkovKernel eta c q (0 : ℝ) z ^ (2 : ℝ)) ^
          (1 / (2 : ℝ)) *
      (∫ z : ℝ, Z z ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
  have hJmeas : AEStronglyMeasurable J (volume.prod volume) := by
    apply Measurable.aestronglyMeasurable
    dsimp [J]
    exact (((weightedMovingHeatGradientKernel_measurable
      (eta := eta) (c := c) hr).comp
        (measurable_const.prodMk measurable_fst)).mul
      ((weightedMovingHeatMarkovKernel_measurable eta c q).comp
        (measurable_fst.prodMk measurable_snd))).mul
      ((Lp.stronglyMeasurable Z).measurable.comp measurable_snd)
  have hsections : ∀ y : ℝ, Integrable (fun z : ℝ => J (y, z)) := by
    intro y
    have hraw := (weightedMovingHeatMarkovKernel_mul_integrable
      (eta := eta) (c := c) hq y Z).const_mul
        (weightedMovingHeatGradientKernel eta c r x y)
    simpa [J, mul_assoc] using hraw
  have hrowSq : ∀ y : ℝ,
      (∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c q y z ^ (2 : ℝ)) =
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c q (0 : ℝ) z ^ (2 : ℝ) := by
    intro y
    unfold weightedMovingHeatMarkovKernel
    have hshift (a : ℝ) :
        (∫ z : ℝ, heatKernel q (a - z) ^ (2 : ℝ)) =
          ∫ z : ℝ, heatKernel q z ^ (2 : ℝ) := by
      calc
        (∫ z : ℝ, heatKernel q (a - z) ^ (2 : ℝ)) =
            ∫ z : ℝ, (fun w : ℝ => heatKernel q w ^ (2 : ℝ))
              (z + (-a)) := by
                apply integral_congr_ae
                filter_upwards with z
                rw [← heatKernel_neg]
                congr 3
                ring
        _ = ∫ z : ℝ, heatKernel q z ^ (2 : ℝ) :=
          integral_add_right_eq_self
            (fun w : ℝ => heatKernel q w ^ (2 : ℝ)) (-a)
    rw [hshift (y + (c - 2 * eta) * q)]
    simpa only [zero_add] using (hshift ((c - 2 * eta) * q)).symm
  have hholder : ∀ y : ℝ,
      ∫ z : ℝ, ‖weightedMovingHeatMarkovKernel eta c q y z‖ * ‖Z z‖ ≤ K := by
    intro y
    have hheat : MemLp (weightedMovingHeatMarkovKernel eta c q y)
        (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using weightedMovingHeatMarkovKernel_memLp_two
        (eta := eta) (c := c) hq y
    have hZ : MemLp (Z : ℝ → ℝ) (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using Lp.memLp Z
    have hraw := integral_mul_norm_le_Lp_mul_Lq
      (p := (2 : ℝ)) (q := (2 : ℝ)) (μ := volume)
      (f := weightedMovingHeatMarkovKernel eta c q y) (g := (Z : ℝ → ℝ))
      Real.HolderConjugate.two_two hheat hZ
    calc
      ∫ z : ℝ, ‖weightedMovingHeatMarkovKernel eta c q y z‖ * ‖Z z‖ ≤
          (∫ z : ℝ,
              weightedMovingHeatMarkovKernel eta c q y z ^ (2 : ℝ)) ^
                (1 / (2 : ℝ)) *
            (∫ z : ℝ, Z z ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hraw
      _ = K := by rw [hrowSq y]
  have hsecMeas : AEStronglyMeasurable
      (fun y : ℝ => ∫ z : ℝ, ‖J (y, z)‖) volume :=
    hJmeas.norm.integral_prod_right'
  have hmajorInt : Integrable
      (fun y : ℝ => K *
        |weightedMovingHeatGradientKernel eta c r x y|) volume :=
    (weightedMovingHeatGradientKernel_abs_row_integrable
      (eta := eta) (c := c) hr x).const_mul K
  have hsecBound : ∀ y : ℝ,
      (∫ z : ℝ, ‖J (y, z)‖) ≤
        K * |weightedMovingHeatGradientKernel eta c r x y| := by
    intro y
    rw [show (∫ z : ℝ, ‖J (y, z)‖) =
        |weightedMovingHeatGradientKernel eta c r x y| *
          ∫ z : ℝ,
            ‖weightedMovingHeatMarkovKernel eta c q y z‖ * ‖Z z‖ by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [J]
      simp only [abs_mul]
      ring]
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (hholder y) (abs_nonneg _)
  exact (integrable_prod_iff hJmeas).2
    ⟨Eventually.of_forall hsections,
      hmajorInt.mono' hsecMeas (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hsecBound y)⟩
/-- Positive-time `L²` composition law
`(∂ₓS(r)) S(q) = ∂ₓS(r+q)`. -/
theorem weightedMovingHeatGradientL2CLM_comp_heat
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (weightedMovingHeatGradientL2CLM eta c r hr).comp
        (weightedMovingHeatL2CLM eta c q hq) =
      weightedMovingHeatGradientL2CLM eta c (r + q) (add_pos hr hq) := by
  ext Z
  simp only [ContinuousLinearMap.comp_apply, weightedMovingHeatL2CLM_apply]
  have houter := weightedMovingHeatGradientL2CLM_kernel_coe_ae
    (eta := eta) (c := c) hr (weightedMovingHeatL2Fun eta c q hq Z)
  have hinner := weightedMovingHeatL2Fun_coe_ae
    (eta := eta) (c := c) hq Z
  have hright := weightedMovingHeatGradientL2CLM_kernel_coe_ae
    (eta := eta) (c := c) (add_pos hr hq) Z
  filter_upwards [houter, hright] with x hxOuter hxRight
  rw [hxOuter, hxRight]
  have hreplace :
      (∫ y : ℝ,
          weightedMovingHeatGradientKernel eta c r x y *
            (((weightedMovingHeatL2Fun eta c q hq Z : WholeLineRealL2) :
              ℝ → ℝ) y)) =
        ∫ y : ℝ,
          weightedMovingHeatGradientKernel eta c r x y *
            weightedMovingHeatEta eta c q (Z : ℝ → ℝ) y := by
    apply integral_congr_ae
    filter_upwards [hinner] with y hy
    rw [hy]
  rw [hreplace]
  unfold weightedMovingHeatEta
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatGradientKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  have hswap := integral_integral_swap
    (f := fun y z : ℝ => J (y, z))
    (weightedMovingHeatGradientKernel_comp_integrable
      (eta := eta) (c := c) (x := x) hr hq Z)
  rw [show
      (∫ y : ℝ,
          weightedMovingHeatGradientKernel eta c r x y *
            (weightedMovingHeatGrowth eta c q *
              ∫ z : ℝ,
                weightedMovingHeatMarkovKernel eta c q y z * Z z)) =
        weightedMovingHeatGrowth eta c q *
          ∫ y : ℝ, ∫ z : ℝ, J (y, z) by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [show
        (∫ z : ℝ, J (y, z)) =
          weightedMovingHeatGradientKernel eta c r x y *
            ∫ z : ℝ,
              weightedMovingHeatMarkovKernel eta c q y z * Z z by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [J]
      ring]
    ring]
  rw [hswap]
  rw [show
      weightedMovingHeatGrowth eta c q *
          (∫ z : ℝ, ∫ y : ℝ, J (y, z)) =
        ∫ z : ℝ,
          weightedMovingHeatGradientKernel eta c (r + q) x z * Z z by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp [J]
    rw [integral_mul_const, ← mul_assoc,
      weightedMovingHeatGradientKernel_convolution_add hr hq]]
theorem weightedMovingHeatL2Gradient_of_pos
    {eta c r : ℝ} (hr : 0 < r) :
    weightedMovingHeatL2Gradient eta c r =
      weightedMovingHeatGradientL2CLM eta c r hr := by
  simp only [weightedMovingHeatL2Gradient, dif_pos hr]
/-- Totalized composition law at a nonnegative later heat time. -/
theorem weightedMovingHeatL2Gradient_comp_semigroup_add
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) :
    (weightedMovingHeatL2Gradient eta c r).comp
        (weightedMovingHeatL2Semigroup eta c q) =
      weightedMovingHeatL2Gradient eta c (r + q) := by
  rcases hq.eq_or_lt with hq0 | hq
  · subst q
    rw [weightedMovingHeatL2Semigroup_zero, add_zero]
    ext Z
    rfl
  · rw [weightedMovingHeatL2Gradient_of_pos hr,
      weightedMovingHeatL2Semigroup_of_pos hq,
      weightedMovingHeatL2Gradient_of_pos (add_pos hr hq)]
    exact weightedMovingHeatGradientL2CLM_comp_heat hr hq
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- On a positive lag interval, the weighted heat orbit is Lipschitz in time
with the expected inverse distance from the zero-lag face. -/
theorem weightedMovingHeatL2Semigroup_sub_norm_le_of_positive_lag
    {eta c H r h : ℝ}
    (hr : 0 < r) (hh : 0 ≤ h) (hrhH : r + h ≤ H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Semigroup eta c (r + h) Z -
        weightedMovingHeatL2Semigroup eta c r Z‖ ≤
      (weightedMovingHeatGeneratorHorizonConst eta c H * r⁻¹ * ‖Z‖) * h := by
  have hH : 0 ≤ H := hr.le.trans (le_add_of_nonneg_right hh) |>.trans hrhH
  have hsegPos : ∀ q ∈ Set.Icc r (r + h), 0 < q := by
    intro q hq
    exact hr.trans_le hq.1
  have hderiv : ∀ q ∈ Set.Icc r (r + h),
      HasDerivWithinAt
        (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s Z)
        (weightedMovingHeatL2Generator eta c q Z)
        (Set.Icc r (r + h)) q := by
    intro q hq
    exact (weightedMovingHeatL2Semigroup_orbit_hasDerivAt
      (eta := eta) (c := c) (hsegPos q hq) Z).hasDerivWithinAt
  have hbound : ∀ q ∈ Set.Icc r (r + h),
      ‖weightedMovingHeatL2Generator eta c q Z‖ ≤
        weightedMovingHeatGeneratorHorizonConst eta c H * r⁻¹ * ‖Z‖ := by
    intro q hq
    have hqH : q ≤ H := hq.2.trans hrhH
    have hop := weightedMovingHeatL2Generator_norm_le_horizon eta c H q
      ⟨hsegPos q hq, hqH⟩
    have hmap : ‖weightedMovingHeatL2Generator eta c q Z‖ ≤
        ‖weightedMovingHeatL2Generator eta c q‖ * ‖Z‖ :=
      ContinuousLinearMap.le_opNorm _ Z
    have hinv : q ^ (-(1 : ℝ)) ≤ r⁻¹ := by
      rw [Real.rpow_neg_one]
      simpa only [one_div] using one_div_le_one_div_of_le hr hq.1
    calc
      ‖weightedMovingHeatL2Generator eta c q Z‖ ≤
          ‖weightedMovingHeatL2Generator eta c q‖ * ‖Z‖ := hmap
      _ ≤ (weightedMovingHeatGeneratorHorizonConst eta c H *
            q ^ (-(1 : ℝ))) * ‖Z‖ := by
        exact mul_le_mul_of_nonneg_right hop (norm_nonneg Z)
      _ ≤ (weightedMovingHeatGeneratorHorizonConst eta c H * r⁻¹) *
            ‖Z‖ := by
        gcongr
        exact weightedMovingHeatGeneratorHorizonConst_nonneg hH
      _ = weightedMovingHeatGeneratorHorizonConst eta c H * r⁻¹ * ‖Z‖ :=
        rfl
  have hmvt := (convex_Icc r (r + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr (le_add_of_nonneg_right hh))
      (right_mem_Icc.mpr (le_add_of_nonneg_right hh))
  simpa only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh] using hmvt
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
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
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- Apply-level positive-lag time modulus for the first spatial heat
derivative. -/
theorem weightedMovingHeatL2Gradient_sub_apply_norm_le_of_positive_lag
    {eta c H r h : ℝ}
    (hr : 0 < r) (hh : 0 ≤ h) (hrhH : r + h ≤ H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Gradient eta c (r + h) Z -
        weightedMovingHeatL2Gradient eta c r Z‖ ≤
      (weightedMovingHeatGrowth eta c (r / 2) /
          Real.sqrt (Real.pi * (r / 2)) *
        weightedMovingHeatGeneratorHorizonConst eta c H *
          (r / 2)⁻¹ * h) * ‖Z‖ := by
  have hrs : 0 < r / 2 := by linarith
  have hq0 : 0 ≤ r / 2 := hrs.le
  have hqh0 : 0 ≤ r / 2 + h := add_nonneg hq0 hh
  have hsum0 : r / 2 + r / 2 = r := by ring
  have hsumh : r / 2 + (r / 2 + h) = r + h := by ring
  have hcomp0 := congrArg
    (fun A : WholeLineRealL2 →L[ℝ] WholeLineRealL2 => A Z)
    (weightedMovingHeatL2Gradient_comp_semigroup_add
      (eta := eta) (c := c) hrs hq0)
  have hcomph := congrArg
    (fun A : WholeLineRealL2 →L[ℝ] WholeLineRealL2 => A Z)
    (weightedMovingHeatL2Gradient_comp_semigroup_add
      (eta := eta) (c := c) hrs hqh0)
  have hrep0 :
      weightedMovingHeatL2Gradient eta c (r / 2)
          (weightedMovingHeatL2Semigroup eta c (r / 2) Z) =
        weightedMovingHeatL2Gradient eta c r Z := by
    simpa only [ContinuousLinearMap.comp_apply, hsum0] using hcomp0
  have hreph :
      weightedMovingHeatL2Gradient eta c (r / 2)
          (weightedMovingHeatL2Semigroup eta c (r / 2 + h) Z) =
        weightedMovingHeatL2Gradient eta c (r + h) Z := by
    simpa only [ContinuousLinearMap.comp_apply, hsumh] using hcomph
  rw [← hreph, ← hrep0, ← map_sub]
  have hsemi := weightedMovingHeatL2Semigroup_sub_norm_le_of_positive_lag
    (eta := eta) (c := c) (H := H) hrs hh
      (by linarith : r / 2 + h ≤ H) Z
  rw [weightedMovingHeatL2Gradient_of_pos hrs]
  calc
    ‖weightedMovingHeatGradientL2CLM eta c (r / 2) hrs
        (weightedMovingHeatL2Semigroup eta c (r / 2 + h) Z -
          weightedMovingHeatL2Semigroup eta c (r / 2) Z)‖ ≤
        (weightedMovingHeatGrowth eta c (r / 2) /
            Real.sqrt (Real.pi * (r / 2))) *
          ‖weightedMovingHeatL2Semigroup eta c (r / 2 + h) Z -
            weightedMovingHeatL2Semigroup eta c (r / 2) Z‖ :=
      weightedMovingHeatGradientL2CLM_apply_norm_le hrs _
    _ ≤ (weightedMovingHeatGrowth eta c (r / 2) /
            Real.sqrt (Real.pi * (r / 2))) *
          ((weightedMovingHeatGeneratorHorizonConst eta c H *
            (r / 2)⁻¹ * ‖Z‖) * h) :=
      mul_le_mul_of_nonneg_left hsemi
        (weightedMovingHeatGradientMass_nonneg hrs)
    _ = _ := by ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedMovingHeatGradientHorizonConst_nonneg
    (eta c H : ℝ) :
    0 ≤ weightedMovingHeatGradientHorizonConst eta c H := by
  unfold weightedMovingHeatGradientHorizonConst
  positivity
theorem weightedMovingHeatGradientTimeHorizonConst_nonneg
    {eta c H : ℝ} (hH : 0 ≤ H) :
    0 ≤ weightedMovingHeatGradientTimeHorizonConst eta c H := by
  unfold weightedMovingHeatGradientTimeHorizonConst
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg
        (weightedMovingHeatGradientHorizonConst_nonneg eta c H)
        (weightedMovingHeatGeneratorHorizonConst_nonneg hH))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _))
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)
theorem weightedMovingHeatGradientMass_le_horizon_rpow_neg_half
    {eta c H r : ℝ} (hr : 0 < r) (hrH : r ≤ H) :
    weightedMovingHeatGrowth eta c r / Real.sqrt (Real.pi * r) ≤
      weightedMovingHeatGradientHorizonConst eta c H *
        r ^ (-(1 / 2 : ℝ)) := by
  have hgrowth : weightedMovingHeatGrowth eta c r ≤
      Real.exp (|eta ^ 2 - c * eta| * H) :=
    weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc ⟨hr.le, hrH⟩
  have hsqrtPi : 0 < Real.sqrt Real.pi :=
    Real.sqrt_pos.mpr Real.pi_pos
  have hsqrtR : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  calc
    weightedMovingHeatGrowth eta c r / Real.sqrt (Real.pi * r) ≤
        Real.exp (|eta ^ 2 - c * eta| * H) /
          Real.sqrt (Real.pi * r) := by gcongr
    _ = (Real.exp (|eta ^ 2 - c * eta| * H) / Real.sqrt Real.pi) *
          r ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul Real.pi_pos.le,
        Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
      field_simp [ne_of_gt hsqrtPi, ne_of_gt hsqrtR]
    _ = weightedMovingHeatGradientHorizonConst eta c H *
          r ^ (-(1 / 2 : ℝ)) := rfl
/-- Horizon-uniform `r^(-1/2)` bound for the totalized heat gradient. -/
theorem weightedMovingHeatL2Gradient_apply_norm_le_rpow_neg_half
    {eta c H r : ℝ} (hr0 : 0 ≤ r) (hrH : r ≤ H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Gradient eta c r Z‖ ≤
      weightedMovingHeatGradientHorizonConst eta c H *
        r ^ (-(1 / 2 : ℝ)) * ‖Z‖ := by
  rcases hr0.eq_or_lt with hzero | hr
  · rw [← hzero, weightedMovingHeatL2Gradient_zero,
      _root_.zero_apply, norm_zero]
    exact mul_nonneg
      (mul_nonneg
        (weightedMovingHeatGradientHorizonConst_nonneg eta c H)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0) _))
      (norm_nonneg Z)
  · rw [weightedMovingHeatL2Gradient_of_pos hr]
    have hraw := weightedMovingHeatGradientL2CLM_apply_norm_le
      (eta := eta) (c := c) hr Z
    have hgrowth : weightedMovingHeatGrowth eta c r ≤
        Real.exp (|eta ^ 2 - c * eta| * H) :=
      weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc ⟨hr.le, hrH⟩
    have hsqrtPi : 0 < Real.sqrt Real.pi :=
      Real.sqrt_pos.mpr Real.pi_pos
    have hsqrtR : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    calc
      ‖weightedMovingHeatGradientL2CLM eta c r hr Z‖ ≤
          (weightedMovingHeatGrowth eta c r /
            Real.sqrt (Real.pi * r)) * ‖Z‖ := hraw
      _ = (weightedMovingHeatGrowth eta c r / Real.sqrt Real.pi) *
            r ^ (-(1 / 2 : ℝ)) * ‖Z‖ := by
        rw [Real.sqrt_mul Real.pi_pos.le,
          Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
        field_simp [ne_of_gt hsqrtPi, ne_of_gt hsqrtR]
      _ ≤ (Real.exp (|eta ^ 2 - c * eta| * H) / Real.sqrt Real.pi) *
            r ^ (-(1 / 2 : ℝ)) * ‖Z‖ := by
        gcongr
      _ = weightedMovingHeatGradientHorizonConst eta c H *
            r ^ (-(1 / 2 : ℝ)) * ‖Z‖ := rfl
/-- Horizon-uniform positive-lag time modulus in the native
`h * r^(-3/2)` form. -/
theorem weightedMovingHeatL2Gradient_sub_apply_norm_le_rpow_neg_three_half
    {eta c H r h : ℝ}
    (hr : 0 < r) (hh : 0 ≤ h) (hrhH : r + h ≤ H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Gradient eta c (r + h) Z -
        weightedMovingHeatL2Gradient eta c r Z‖ ≤
      weightedMovingHeatGradientTimeHorizonConst eta c H * h *
        r ^ (-(3 / 2 : ℝ)) * ‖Z‖ := by
  have hrs : 0 < r / 2 := by linarith
  have hH : 0 ≤ H := hr.le.trans (le_add_of_nonneg_right hh) |>.trans hrhH
  have hrsH : r / 2 ≤ H := by linarith
  have hmass := weightedMovingHeatGradientMass_le_horizon_rpow_neg_half
    (eta := eta) (c := c) hrs hrsH
  have hraw :=
    weightedMovingHeatL2Gradient_sub_apply_norm_le_of_positive_lag
      (eta := eta) (c := c) hr hh hrhH Z
  have hgen : 0 ≤ weightedMovingHeatGeneratorHorizonConst eta c H :=
    weightedMovingHeatGeneratorHorizonConst_nonneg hH
  have hinv : 0 ≤ (r / 2)⁻¹ := inv_nonneg.mpr hrs.le
  have hhalf :
      (r / 2) ^ (-(1 / 2 : ℝ)) =
        (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) *
          r ^ (-(1 / 2 : ℝ)) := by
    rw [show r / 2 = (1 / 2 : ℝ) * r by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.le]
  have hone :
      (r / 2) ^ (-(1 : ℝ)) =
        (1 / 2 : ℝ) ^ (-(1 : ℝ)) * r ^ (-(1 : ℝ)) := by
    rw [show r / 2 = (1 / 2 : ℝ) * r by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.le]
  have hcombine :
      r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 : ℝ)) =
        r ^ (-(3 / 2 : ℝ)) := by
    calc
      r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 : ℝ)) =
          r ^ (-(1 / 2 : ℝ) + -(1 : ℝ)) :=
        (Real.rpow_add hr _ _).symm
      _ = r ^ (-(3 / 2 : ℝ)) := by congr 1; ring
  calc
    ‖weightedMovingHeatL2Gradient eta c (r + h) Z -
        weightedMovingHeatL2Gradient eta c r Z‖ ≤
        (weightedMovingHeatGrowth eta c (r / 2) /
            Real.sqrt (Real.pi * (r / 2)) *
          weightedMovingHeatGeneratorHorizonConst eta c H *
            (r / 2)⁻¹ * h) * ‖Z‖ := hraw
    _ ≤ ((weightedMovingHeatGradientHorizonConst eta c H *
            (r / 2) ^ (-(1 / 2 : ℝ))) *
          weightedMovingHeatGeneratorHorizonConst eta c H *
            (r / 2)⁻¹ * h) * ‖Z‖ := by
      gcongr
    _ = weightedMovingHeatGradientTimeHorizonConst eta c H * h *
          r ^ (-(3 / 2 : ℝ)) * ‖Z‖ := by
      rw [show (r / 2)⁻¹ = (r / 2) ^ (-(1 : ℝ)) by
        exact (Real.rpow_neg_one (r / 2)).symm,
        hhalf, hone]
      calc
        ((weightedMovingHeatGradientHorizonConst eta c H *
                ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) *
                  r ^ (-(1 / 2 : ℝ)))) *
              weightedMovingHeatGeneratorHorizonConst eta c H *
                ((1 / 2 : ℝ) ^ (-(1 : ℝ)) *
                  r ^ (-(1 : ℝ))) * h) * ‖Z‖ =
            weightedMovingHeatGradientTimeHorizonConst eta c H * h *
              (r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 : ℝ))) * ‖Z‖ := by
          unfold weightedMovingHeatGradientTimeHorizonConst
          ring
        _ = _ := by rw [hcombine]
/-- Exact mass of a translated inverse-square-root singularity. -/
theorem intervalIntegral_sub_rpow_neg_half_eq_two_sqrt
    {a b : ℝ} (hab : a ≤ b) :
    (∫ q in a..b, (b - q) ^ (-(1 / 2 : ℝ))) =
      2 * Real.sqrt (b - a) := by
  rw [intervalIntegral.integral_comp_sub_left
    (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) b]
  rw [sub_self]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  rw [show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by ring,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero,
    show (b - a) ^ (1 / 2 : ℝ) = Real.sqrt (b - a) by
      exact (Real.sqrt_eq_rpow (b - a)).symm]
  ring
/-- Integrability of a translated inverse-square-root singularity. -/
theorem intervalIntegrable_sub_rpow_neg_half_between
    (a b : ℝ) :
    IntervalIntegrable (fun q : ℝ => (b - q) ^ (-(1 / 2 : ℝ)))
      volume a b := by
  have hbase : IntervalIntegrable
      (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume (b - b) (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcomp := (hbase.comp_sub_left b).symm
  simpa only [sub_sub_cancel, sub_self, sub_zero] using hcomp
/-- Bochner integration of a translated inverse-square-root majorant. -/
theorem wholeLineRealL2_intervalIntegral_norm_le_sub_rpow_neg_half
    {a b C : ℝ} (hab : a ≤ b)
    {Z : ℝ → WholeLineRealL2}
    (hZ : IntervalIntegrable Z volume a b)
    (hmajor : ∀ q ∈ Set.Icc a b,
      ‖Z q‖ ≤ C * (b - q) ^ (-(1 / 2 : ℝ))) :
    ‖∫ q in a..b, Z q‖ ≤ 2 * C * Real.sqrt (b - a) := by
  let g : ℝ → ℝ := fun q => C * (b - q) ^ (-(1 / 2 : ℝ))
  have hg : IntervalIntegrable g volume a b :=
    (intervalIntegrable_sub_rpow_neg_half_between a b).const_mul C
  have hbound := wholeLineRealL2_intervalIntegral_norm_le_of_majorant
    hab hZ hg hmajor
  calc
    ‖∫ q in a..b, Z q‖ ≤ ∫ q in a..b, g q := hbound
    _ = C * (∫ q in a..b, (b - q) ^ (-(1 / 2 : ℝ))) := by
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul]
    _ = 2 * C * Real.sqrt (b - a) := by
      rw [intervalIntegral_sub_rpow_neg_half_eq_two_sqrt hab]
      ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The scalar weighted heat-gradient depends only on the almost-everywhere
class of its `L²` datum. -/
theorem weightedMovingHeatGradientEta_congr_ae
    {eta c t : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume] g) (x : ℝ) :
    weightedMovingHeatGradientEta eta c t f x =
      weightedMovingHeatGradientEta eta c t g x := by
  unfold weightedMovingHeatGradientEta
  congr 1
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]
/-- A bounded measurable datum has the scalar weighted heat-gradient as the
classical spatial derivative of its positive-time weighted heat orbit. -/
theorem weightedMovingHeatEta_spatial_hasDerivAt_of_bounded
    {eta c t x C : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf : ∀ y, |f y| ≤ C) :
    HasDerivAt (weightedMovingHeatEta eta c t f)
      (weightedMovingHeatGradientEta eta c t f x) x := by
  have hbase := wholeLineDriftHeatOp_spatial_hasDerivAt_of_bounded
    (d := c - 2 * eta) (x := x) ht hf_meas hf
  have hscaled := hbase.const_mul (weightedMovingHeatGrowth eta c t)
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  refine (hscaled.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)).congr_deriv (Eq.symm ?_)
  · unfold weightedMovingHeatEta weightedMovingHeatMarkovKernel
      wholeLineDriftHeatOp wholeLineCauchyMovingHeatOp
      wholeLineCauchyHeatOp modifiedSemigroup heatSemigroup
    congr 1
    rw [← mul_assoc, hexp, one_mul]
  · unfold weightedMovingHeatGradientEta wholeLineDriftHeatGradOp
      wholeLineCauchyHeatGradOp
    congr 1
    have hintegrand : (fun y : ℝ => Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y))
              (x + (c - 2 * eta) * t) * f y)) =
        fun y => Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * eta) * t - y) * f y) := by
      funext y
      rw [deriv_comp_sub_const]
    rw [hintegrand, integral_const_mul, ← mul_assoc, hexp, one_mul]
/-- Scalar representative of a heat-gradient Bochner history.  As for the
value semigroup, only local space-time product integrability is needed to
justify Fubini on the unbounded spatial line. -/
theorem weightedMovingHeatL2Gradient_intervalIntegral_coe_ae
    {eta c a r : ℝ} (har : a ≤ r)
    {f : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hFrep : ∀ q ∈ Set.Ioc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hDint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
      volume a r)
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ℝ × ℝ => A.indicator
          (weightedMovingHeatGradientEta eta c (r - z.1) (f z.1)) z.2)
        ((volume.restrict (Set.Ioc a r)).prod volume)) :
    ((((∫ q in a..r,
          weightedMovingHeatL2Gradient eta c (r - q) (F q)) :
        WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ q in a..r,
        weightedMovingHeatGradientEta eta c (r - q) (f q) x) := by
  have hDrep : ∀ᵐ q ∂(volume.restrict (Set.Ioc a r)),
      (((weightedMovingHeatL2Gradient eta c (r - q) (F q) :
          WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedMovingHeatGradientEta eta c (r - q) (f q)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (Measure.ae_ne volume r).filter_mono ae_restrict_le] with q hq hqr
    have hlag : 0 < r - q := sub_pos.mpr (lt_of_le_of_ne hq.2 hqr)
    rw [weightedMovingHeatL2Gradient_of_pos hlag]
    exact (weightedMovingHeatGradientL2CLM_coe_ae hlag (F q)).trans
      (Eventually.of_forall fun x =>
        weightedMovingHeatGradientEta_congr_ae (hFrep q hq) x)
  exact wholeLineRealL2_intervalIntegral_coe_ae_of_local_prod_integrable
    har hDint hDrep hlocal
/-- Uniform exact-weight forcing control and strong measurability produce
the Bochner-integrable heat-gradient history.  The only endpoint
singularity is `(r-q)⁻¹ᐟ²`, which is integrable. -/
theorem weightedMovingHeatL2Gradient_intervalIntegrable_of_uniform_norm_bound
    {eta c a r K : ℝ} (har : a ≤ r) (_hK : 0 ≤ K)
    {F : ℝ → WholeLineRealL2}
    (hF : ∀ q ∈ Set.Icc a r, ‖F q‖ ≤ K)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
      (volume.restrict (Set.Icc a r))) :
    IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
      volume a r := by
  let A := weightedMovingHeatGradientHorizonConst eta c (r - a)
  have hA : 0 ≤ A :=
    weightedMovingHeatGradientHorizonConst_nonneg eta c (r - a)
  have hmajor : IntervalIntegrable
      (fun q : ℝ => A * K * (r - q) ^ (-(1 / 2 : ℝ)))
      volume a r := by
    exact (intervalIntegrable_sub_rpow_neg_half_between a r).const_mul
      (A * K)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le har] at hmajor ⊢
  apply hmajor.mono' hhist_meas
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
  have hlag0 : 0 ≤ r - q := sub_nonneg.mpr hq.2
  have hlagH : r - q ≤ r - a := by linarith [hq.1]
  calc
    ‖weightedMovingHeatL2Gradient eta c (r - q) (F q)‖ ≤
        A * (r - q) ^ (-(1 / 2 : ℝ)) * ‖F q‖ := by
      exact weightedMovingHeatL2Gradient_apply_norm_le_rpow_neg_half
        hlag0 hlagH (F q)
    _ ≤ A * (r - q) ^ (-(1 / 2 : ℝ)) * K :=
      mul_le_mul_of_nonneg_left (hF q hq)
        (mul_nonneg hA (Real.rpow_nonneg hlag0 _))
    _ = A * K * (r - q) ^ (-(1 / 2 : ℝ)) := by ring
/-- Any concrete function represented almost everywhere by an element of
`WholeLineRealL2` has an integrable square. -/
theorem integrable_sq_of_wholeLineRealL2_ae_eq
    (Z : WholeLineRealL2) {w : ℝ → ℝ}
    (hrep : ((Z : ℝ → ℝ) =ᵐ[volume] w)) :
    Integrable (fun x : ℝ => w x ^ 2) volume := by
  have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
  refine hZsq.congr ?_
  filter_upwards [hrep] with x hx
  exact congrArg (fun z : ℝ => z ^ 2) hx
/-- The full spatial-gradient candidate is square-root Hölder on every
positive interior window.  The forcing is required only to be uniformly
bounded in the exact weighted `L²` space, together with the two Bochner
integrability statements which define the Duhamel histories. -/
theorem weightedMovingHeatFullGradientCandidate_sub_norm_le_sqrt
    {eta c a R s t delta K : ℝ}
    (hdelta : 0 < delta) (hK : 0 ≤ K)
    (haR : a < R)
    (hsInterior : a + delta ≤ s) (hst : s ≤ t) (htR : t ≤ R)
    (hstep : 0 < t - s)
    (hsmall : t - s ≤ min (delta / 2) 1)
    {F : ℝ → WholeLineRealL2} (Z₀ : WholeLineRealL2)
    (hF : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K)
    (hTint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (t - q) (F q))
      volume a t)
    (hSint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (s - q) (F q))
      volume a s) :
    ‖weightedMovingHeatFullGradientCandidate eta c a Z₀ F t -
        weightedMovingHeatFullGradientCandidate eta c a Z₀ F s‖ ≤
      (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
          (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖ +
        5 * weightedMovingHeatGradientHorizonConst eta c (R - a) * K +
        2 * weightedMovingHeatGradientTimeHorizonConst eta c (R - a) * K) *
        Real.sqrt (t - s) := by
  have has : a ≤ s := by linarith
  have hr : 0 < s - a := by linarith
  have hh0 : 0 ≤ t - s := hstep.le
  have hrhR : (s - a) + (t - s) ≤ R - a := by linarith
  have hfar : a ≤ s - (t - s) := by
    have hhdelta : t - s ≤ delta / 2 :=
      hsmall.trans (min_le_left _ _)
    linarith
  have hhom0 :=
    weightedMovingHeatL2Gradient_sub_apply_norm_le_rpow_neg_three_half
      (eta := eta) (c := c) hr hh0 hrhR Z₀
  have hstep_one : t - s ≤ 1 := hsmall.trans (min_le_right _ _)
  have hle_sqrt : t - s ≤ Real.sqrt (t - s) := by
    rw [Real.le_sqrt' hstep]
    nlinarith
  have hH : 0 ≤ R - a := sub_nonneg.mpr haR.le
  have hB : 0 ≤
      weightedMovingHeatGradientTimeHorizonConst eta c (R - a) :=
    weightedMovingHeatGradientTimeHorizonConst_nonneg hH
  have hcoef : 0 ≤
      weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
        (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖ := by positivity
  have hhom :
      ‖weightedMovingHeatL2Gradient eta c (t - a) Z₀ -
          weightedMovingHeatL2Gradient eta c (s - a) Z₀‖ ≤
        (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
          (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖) *
          Real.sqrt (t - s) := by
    calc
      ‖weightedMovingHeatL2Gradient eta c (t - a) Z₀ -
          weightedMovingHeatL2Gradient eta c (s - a) Z₀‖ =
          ‖weightedMovingHeatL2Gradient eta c
              ((s - a) + (t - s)) Z₀ -
            weightedMovingHeatL2Gradient eta c (s - a) Z₀‖ := by
        congr 3
        ring_nf
      _ ≤ (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
            (s - a) ^ (-(3 / 2 : ℝ)) * (t - s)) * ‖Z₀‖ := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hhom0
      _ = (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
            (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖) * (t - s) := by ring
      _ ≤ (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
            (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖) *
            Real.sqrt (t - s) :=
        mul_le_mul_of_nonneg_left hle_sqrt hcoef
  have hduh := weightedMovingHeatL2Gradient_duhamel_sub_norm_le_sqrt
    (eta := eta) (c := c) haR hK has hst htR hstep hfar
      hF hTint hSint
  unfold weightedMovingHeatFullGradientCandidate
  calc
    ‖(weightedMovingHeatL2Gradient eta c (t - a) Z₀ +
          ∫ q in a..t,
            weightedMovingHeatL2Gradient eta c (t - q) (F q)) -
        (weightedMovingHeatL2Gradient eta c (s - a) Z₀ +
          ∫ q in a..s,
            weightedMovingHeatL2Gradient eta c (s - q) (F q))‖ ≤
        ‖weightedMovingHeatL2Gradient eta c (t - a) Z₀ -
            weightedMovingHeatL2Gradient eta c (s - a) Z₀‖ +
          ‖(∫ q in a..t,
              weightedMovingHeatL2Gradient eta c (t - q) (F q)) -
            ∫ q in a..s,
              weightedMovingHeatL2Gradient eta c (s - q) (F q)‖ := by
      have hrearrange :
          (weightedMovingHeatL2Gradient eta c (t - a) Z₀ +
              ∫ q in a..t,
                weightedMovingHeatL2Gradient eta c (t - q) (F q)) -
            (weightedMovingHeatL2Gradient eta c (s - a) Z₀ +
              ∫ q in a..s,
                weightedMovingHeatL2Gradient eta c (s - q) (F q)) =
          (weightedMovingHeatL2Gradient eta c (t - a) Z₀ -
              weightedMovingHeatL2Gradient eta c (s - a) Z₀) +
            ((∫ q in a..t,
                weightedMovingHeatL2Gradient eta c (t - q) (F q)) -
              ∫ q in a..s,
                weightedMovingHeatL2Gradient eta c (s - q) (F q)) := by
        abel
      rw [hrearrange]
      exact norm_add_le _ _
    _ ≤ (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
            (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖) * Real.sqrt (t - s) +
        (5 * weightedMovingHeatGradientHorizonConst eta c (R - a) * K +
          2 * weightedMovingHeatGradientTimeHorizonConst eta c (R - a) * K) *
          Real.sqrt (t - s) := add_le_add hhom hduh
    _ = _ := by ring
/-- Measurable-history specialization of the full gradient modulus.  The
integrable inverse-square-root endpoint majorant is discharged internally. -/
theorem weightedMovingHeatFullGradientCandidate_sub_norm_le_sqrt_of_history_measurable
    {eta c a R s t delta K : ℝ}
    (hdelta : 0 < delta) (hK : 0 ≤ K)
    (haR : a < R)
    (hsInterior : a + delta ≤ s) (hst : s ≤ t) (htR : t ≤ R)
    (hstep : 0 < t - s)
    (hsmall : t - s ≤ min (delta / 2) 1)
    {F : ℝ → WholeLineRealL2} (Z₀ : WholeLineRealL2)
    (hF : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K)
    (hhist_meas : ∀ r ∈ Set.Icc a R,
      AEStronglyMeasurable
        (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
        (volume.restrict (Set.Icc a r))) :
    ‖weightedMovingHeatFullGradientCandidate eta c a Z₀ F t -
        weightedMovingHeatFullGradientCandidate eta c a Z₀ F s‖ ≤
      (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
          (s - a) ^ (-(3 / 2 : ℝ)) * ‖Z₀‖ +
        5 * weightedMovingHeatGradientHorizonConst eta c (R - a) * K +
        2 * weightedMovingHeatGradientTimeHorizonConst eta c (R - a) * K) *
        Real.sqrt (t - s) := by
  have has : a ≤ s := by linarith
  have hat : a ≤ t := has.trans hst
  have hsR : s ≤ R := hst.trans htR
  have hTint :=
    weightedMovingHeatL2Gradient_intervalIntegrable_of_uniform_norm_bound
      (eta := eta) (c := c) hat hK
      (fun q hq => hF q ⟨hq.1, hq.2.trans htR⟩)
      (hhist_meas t ⟨hat, htR⟩)
  have hSint :=
    weightedMovingHeatL2Gradient_intervalIntegrable_of_uniform_norm_bound
      (eta := eta) (c := c) has hK
      (fun q hq => hF q ⟨hq.1, hq.2.trans hsR⟩)
      (hhist_meas s ⟨has, hsR⟩)
  exact weightedMovingHeatFullGradientCandidate_sub_norm_le_sqrt
    hdelta hK haR hsInterior hst htR hstep hsmall Z₀ hF hTint hSint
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
/-- The square norm of a difference of two `L²` classes is the square
integral of the difference of any chosen pointwise representatives. -/
theorem wholeLineRealL2_norm_sub_sq_eq_integral_sub_sq_of_aeEq
    (Z W : WholeLineRealL2) {f g : ℝ → ℝ}
    (hZ : ((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f)
    (hW : ((W : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g) :
    ‖Z - W‖ ^ 2 = ∫ x : ℝ, (f x - g x) ^ 2 := by
  apply wholeLineRealL2_norm_sq_eq_integral_sq_of_aeEq
  filter_upwards [Lp.coeFn_sub Z W, hZ, hW] with x hsub hzx hwx
  rw [hsub]
  simp only [Pi.sub_apply, hzx, hwx]
/-- A Hilbert norm-difference estimate transfers to the corresponding
pointwise square-integral estimate. -/
theorem wholeLineIntegral_sub_sq_le_of_norm_sub_le
    (Z W : WholeLineRealL2) {f g : ℝ → ℝ} {A : ℝ}
    (hZ : ((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f)
    (hW : ((W : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g)
    (hA : 0 ≤ A) (hnorm : ‖Z - W‖ ≤ A) :
    (∫ x : ℝ, (f x - g x) ^ 2) ≤ A ^ 2 := by
  rw [← wholeLineRealL2_norm_sub_sq_eq_integral_sub_sq_of_aeEq Z W hZ hW]
  exact (sq_le_sq₀ (norm_nonneg _) hA).2 hnorm
/-- A local ordered square-root modulus and a uniform norm bound produce one
square-root Hölder constant for every pair in the closed window. -/
theorem exists_uniform_sqrt_holder_of_local_and_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b rho C B : ℝ} {Z : ℝ → E}
    (hrho : 0 < rho) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbound : ∀ q ∈ Set.Icc a b, ‖Z q‖ ≤ B)
    (hlocal : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      s < t → t - s ≤ rho →
        ‖Z t - Z s‖ ≤ C * Real.sqrt (t - s)) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖Z s - Z t‖ ≤ H * Real.sqrt |s - t| := by
  have hsqrtRho : 0 < Real.sqrt rho := Real.sqrt_pos.2 hrho
  let D : ℝ := 2 * B / Real.sqrt rho
  let H : ℝ := C + D
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hH : 0 ≤ H := add_nonneg hC hD
  refine ⟨H, hH, ?_⟩
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hdiff : |s - t| = t - s := by
      rw [abs_of_nonpos (sub_nonpos.mpr hst.le)]
      ring
    rw [hdiff]
    by_cases hnear : t - s ≤ rho
    · have hraw := hlocal s hs t ht hst hnear
      rw [norm_sub_rev] at hraw
      exact hraw.trans (mul_le_mul_of_nonneg_right
        (show C ≤ H by dsimp only [H]; linarith [hD])
        (Real.sqrt_nonneg _))
    · have hfar : rho ≤ t - s := le_of_not_ge hnear
      have hsqrt_le : Real.sqrt rho ≤ Real.sqrt (t - s) :=
        Real.sqrt_le_sqrt hfar
      calc
        ‖Z s - Z t‖ ≤ ‖Z s‖ + ‖Z t‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hbound s hs) (hbound t ht)
        _ = D * Real.sqrt rho := by
          dsimp only [D]
          rw [div_mul_cancel₀ _ hsqrtRho.ne']
          ring
        _ ≤ D * Real.sqrt (t - s) :=
          mul_le_mul_of_nonneg_left hsqrt_le hD
        _ ≤ H * Real.sqrt (t - s) :=
          mul_le_mul_of_nonneg_right
            (show D ≤ H by dsimp only [H]; linarith [hC])
            (Real.sqrt_nonneg _)
  · simp only [sub_self, norm_zero, abs_zero, Real.sqrt_zero, mul_zero]
    norm_num
  · have hdiff : |s - t| = s - t := abs_of_pos (sub_pos.mpr hts)
    rw [hdiff]
    by_cases hnear : s - t ≤ rho
    · have hraw := hlocal t ht s hs hts hnear
      exact hraw.trans (mul_le_mul_of_nonneg_right
        (show C ≤ H by dsimp only [H]; linarith [hD])
        (Real.sqrt_nonneg _))
    · have hfar : rho ≤ s - t := le_of_not_ge hnear
      have hsqrt_le : Real.sqrt rho ≤ Real.sqrt (s - t) :=
        Real.sqrt_le_sqrt hfar
      calc
        ‖Z s - Z t‖ ≤ ‖Z s‖ + ‖Z t‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hbound s hs) (hbound t ht)
        _ = D * Real.sqrt rho := by
          dsimp only [D]
          rw [div_mul_cancel₀ _ hsqrtRho.ne']
          ring
        _ ≤ D * Real.sqrt (s - t) :=
          mul_le_mul_of_nonneg_left hsqrt_le hD
        _ ≤ H * Real.sqrt (s - t) :=
          mul_le_mul_of_nonneg_right
            (show D ≤ H by dsimp only [H]; linarith [hC])
            (Real.sqrt_nonneg _)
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
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Operator-norm form of the already established apply-level positive-lag
gradient modulus. -/
theorem weightedMovingHeatL2Gradient_sub_norm_le_rpow_neg_three_half
    {eta c H r h : ℝ}
    (hr : 0 < r) (hh : 0 ≤ h) (hrhH : r + h ≤ H) :
    ‖weightedMovingHeatL2Gradient eta c (r + h) -
        weightedMovingHeatL2Gradient eta c r‖ ≤
      weightedMovingHeatGradientTimeHorizonConst eta c H * h *
        r ^ (-(3 / 2 : ℝ)) := by
  have hH : 0 ≤ H := by linarith
  have hC : 0 ≤ weightedMovingHeatGradientTimeHorizonConst eta c H * h *
      r ^ (-(3 / 2 : ℝ)) :=
    mul_nonneg
      (mul_nonneg
        (weightedMovingHeatGradientTimeHorizonConst_nonneg hH) hh)
      (Real.rpow_nonneg hr.le _)
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro Z
  rw [_root_.sub_apply]
  exact weightedMovingHeatL2Gradient_sub_apply_norm_le_rpow_neg_three_half
    hr hh hrhH Z
/-- The totalized weighted heat-gradient operator is norm-continuous at every
strictly positive lag. -/
theorem weightedMovingHeatL2Gradient_continuousAt_of_pos
    {eta c r : ℝ} (hr : 0 < r) :
    ContinuousAt (weightedMovingHeatL2Gradient eta c) r := by
  rw [Metric.continuousAt_iff]
  intro eps heps
  let H : ℝ := 2 * r
  let C : ℝ := weightedMovingHeatGradientTimeHorizonConst eta c H *
    (r / 2) ^ (-(3 / 2 : ℝ))
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hTC : 0 ≤ weightedMovingHeatGradientTimeHorizonConst eta c H :=
    weightedMovingHeatGradientTimeHorizonConst_nonneg hH
  have hrhalf : 0 < r / 2 := by linarith
  have hrpow : 0 ≤ (r / 2) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_nonneg hrhalf.le _
  have hC : 0 ≤ C := mul_nonneg hTC hrpow
  let delta : ℝ := min (r / 2) (eps / (C + 1))
  have hC1 : 0 < C + 1 := by linarith
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min hrhalf (div_pos heps hC1)
  refine ⟨delta, hdelta, ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy
  have hyr : |y - r| < r / 2 :=
    hy.trans_le (min_le_left _ _)
  have hyhalf : r / 2 < y := by
    have hneg : -(r / 2) < y - r := neg_lt_of_abs_lt hyr
    linarith
  have hypos : 0 < y := hrhalf.trans hyhalf
  have hyH : y ≤ H := by
    have hupper : y - r < r / 2 := lt_of_abs_lt hyr
    dsimp only [H]
    linarith
  have hdistSmall : |y - r| < eps / (C + 1) :=
    hy.trans_le (min_le_right _ _)
  have hCdist : C * |y - r| < eps := by
    have hmul : (C + 1) * |y - r| < eps := by
      have habs0 : 0 ≤ |y - r| := abs_nonneg _
      have := mul_lt_mul_of_pos_left hdistSmall hC1
      have hcancel : (C + 1) * (eps / (C + 1)) = eps := by
        field_simp [hC1.ne']
      rw [hcancel] at this
      exact this
    nlinarith [abs_nonneg (y - r)]
  rw [dist_eq_norm]
  rcases le_total r y with hry | hyrle
  · have hstep : 0 ≤ y - r := sub_nonneg.mpr hry
    have hsum : r + (y - r) ≤ H := by simpa using hyH
    have hmod :=
      weightedMovingHeatL2Gradient_sub_norm_le_rpow_neg_three_half
        (eta := eta) (c := c) hr hstep hsum
    have habs : |y - r| = y - r := abs_of_nonneg hstep
    calc
      ‖weightedMovingHeatL2Gradient eta c y -
          weightedMovingHeatL2Gradient eta c r‖ =
          ‖weightedMovingHeatL2Gradient eta c (r + (y - r)) -
            weightedMovingHeatL2Gradient eta c r‖ := by ring_nf
      _ ≤ (weightedMovingHeatGradientTimeHorizonConst eta c H *
            r ^ (-(3 / 2 : ℝ)) * (y - r)) := by
          simpa only [mul_assoc, mul_left_comm, mul_comm] using hmod
      _ ≤ C * |y - r| := by
        rw [habs]
        apply mul_le_mul_of_nonneg_right _ hstep
        dsimp only [C]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hrhalf
            (by linarith : r / 2 ≤ r)
            (by norm_num : -(3 / 2 : ℝ) ≤ 0)) hTC
      _ < eps := hCdist
  · have hstep : 0 ≤ r - y := sub_nonneg.mpr hyrle
    have hsum : y + (r - y) ≤ H := by
      dsimp only [H]
      linarith
    have hmod :=
      weightedMovingHeatL2Gradient_sub_norm_le_rpow_neg_three_half
        (eta := eta) (c := c) hypos hstep hsum
    have habs : |y - r| = r - y := by
      rw [abs_of_nonpos (sub_nonpos.mpr hyrle)]
      ring
    calc
      ‖weightedMovingHeatL2Gradient eta c y -
          weightedMovingHeatL2Gradient eta c r‖ =
          ‖weightedMovingHeatL2Gradient eta c (y + (r - y)) -
            weightedMovingHeatL2Gradient eta c y‖ := by
          rw [show y + (r - y) = r by ring, norm_sub_rev]
      _ ≤ (weightedMovingHeatGradientTimeHorizonConst eta c H *
            y ^ (-(3 / 2 : ℝ)) * (r - y)) := by
          simpa only [mul_assoc, mul_left_comm, mul_comm] using hmod
      _ ≤ C * |y - r| := by
        rw [habs]
        apply mul_le_mul_of_nonneg_right _ hstep
        dsimp only [C]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hrhalf hyhalf.le
            (by norm_num : -(3 / 2 : ℝ) ≤ 0)) hTC
      _ < eps := hCdist
/-- Positive-lag continuity after reversing time about a fixed terminal
time. -/
theorem weightedMovingHeatL2Gradient_terminal_continuousOn_Iio
    (eta c r : ℝ) :
    ContinuousOn (fun q => weightedMovingHeatL2Gradient eta c (r - q))
      (Set.Iio r) := by
  intro q hq
  exact (weightedMovingHeatL2Gradient_continuousAt_of_pos
    (sub_pos.mpr hq)).comp_continuousWithinAt
      (continuousAt_const.sub continuousAt_id).continuousWithinAt
/-- The totalized terminal heat-gradient operator is strongly measurable in
the history variable.  Its only discontinuity is the null terminal slice;
outside the positive-lag half-line it is exactly zero. -/
theorem weightedMovingHeatL2Gradient_terminal_aestronglyMeasurable
    (eta c r : ℝ) :
    AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Gradient eta c (r - q)) volume := by
  let G : ℝ → WholeLineRealL2 →L[ℝ] WholeLineRealL2 :=
    fun q => weightedMovingHeatL2Gradient eta c (r - q)
  have hGlt : AEStronglyMeasurable G (volume.restrict (Set.Iio r)) :=
    (weightedMovingHeatL2Gradient_terminal_continuousOn_Iio eta c r).aestronglyMeasurable
      measurableSet_Iio
  have hind : AEStronglyMeasurable ((Set.Iio r).indicator G) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 hGlt
  refine hind.congr (Eventually.of_forall fun q => ?_)
  by_cases hq : q < r
  · simp [Set.indicator, hq, G]
  · have hlag : r - q ≤ 0 := sub_nonpos.mpr (le_of_not_gt hq)
    simp [Set.indicator, hq, G, weightedMovingHeatL2Gradient,
      not_lt.mpr hlag]
/-- Strong measurability of an exact-weight forcing trajectory passes through
the variable positive-lag heat-gradient operator. -/
theorem weightedMovingHeatL2Gradient_history_aestronglyMeasurable
    {eta c r : ℝ} {F : ℝ → WholeLineRealL2}
    (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
      volume := by
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
    (weightedMovingHeatL2Gradient_terminal_aestronglyMeasurable eta c r) hF
/-- Pointwise semigroup composition for the concrete representatives of an
`L²` datum.  The existing operator semigroup law only gives equality almost
everywhere; this pointwise form is what classical spatial differentiation
needs. -/
theorem weightedMovingHeatEta_comp_l2_data
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (Z : WholeLineRealL2) (x : ℝ) :
    weightedMovingHeatEta eta c r
        (weightedMovingHeatEta eta c q (Z : ℝ → ℝ)) x =
      weightedMovingHeatEta eta c (r + q) (Z : ℝ → ℝ) x := by
  unfold weightedMovingHeatEta
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatMarkovKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun y z : ℝ => J (y, z))
    (weightedMovingHeatMarkovKernel_comp_integrable
      (eta := eta) (c := c) (x := x) hr hq Z)
  rw [show
      (∫ y : ℝ,
          weightedMovingHeatMarkovKernel eta c r x y *
            (weightedMovingHeatGrowth eta c q *
              ∫ z : ℝ,
                weightedMovingHeatMarkovKernel eta c q y z * Z z)) =
        weightedMovingHeatGrowth eta c q *
          ∫ y : ℝ, ∫ z : ℝ, J (y, z) by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [show
        (∫ z : ℝ, J (y, z)) =
          weightedMovingHeatMarkovKernel eta c r x y *
            ∫ z : ℝ,
              weightedMovingHeatMarkovKernel eta c q y z * Z z by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [J]
      ring]
    ring]
  rw [hswap]
  have hkernelComp :
      (∫ z : ℝ, ∫ y : ℝ, J (y, z)) =
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [J]
    rw [integral_mul_const]
    rw [weightedMovingHeatMarkovKernel_convolution_add hr hq]
  rw [hkernelComp]
  have hgrowthComp : weightedMovingHeatGrowth eta c r *
      (weightedMovingHeatGrowth eta c q *
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z) =
      weightedMovingHeatGrowth eta c (r + q) *
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z := by
    unfold weightedMovingHeatGrowth
    rw [← mul_assoc, ← Real.exp_add]
    congr 1
    ring_nf
  exact hgrowthComp
/-- The concrete scalar gradient is the integral operator associated with
the weighted gradient kernel. -/
theorem weightedMovingHeatGradientEta_eq_kernel_integral
    (eta c t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    weightedMovingHeatGradientEta eta c t f x =
      ∫ y : ℝ, weightedMovingHeatGradientKernel eta c t x y * f y := by
  unfold weightedMovingHeatGradientKernel weightedMovingHeatGradientEta
  rw [show (fun y : ℝ => weightedMovingHeatGrowth eta c t *
      deriv (fun z : ℝ => heatKernel t z)
        (x + (c - 2 * eta) * t - y) * f y) =
      fun y => weightedMovingHeatGrowth eta c t *
        (deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y) * f y) by
    funext y
    ring]
  rw [integral_const_mul]
/-- Pointwise gradient/semigroup composition for an `L²` datum. -/
theorem weightedMovingHeatGradientEta_comp_l2_data
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (Z : WholeLineRealL2) (x : ℝ) :
    weightedMovingHeatGradientEta eta c r
        (weightedMovingHeatEta eta c q (Z : ℝ → ℝ)) x =
      weightedMovingHeatGradientEta eta c (r + q)
        (Z : ℝ → ℝ) x := by
  rw [weightedMovingHeatGradientEta_eq_kernel_integral,
    weightedMovingHeatGradientEta_eq_kernel_integral]
  unfold weightedMovingHeatEta
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatGradientKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  have hswap := integral_integral_swap
    (f := fun y z : ℝ => J (y, z))
    (weightedMovingHeatGradientKernel_comp_integrable
      (eta := eta) (c := c) (x := x) hr hq Z)
  rw [show
      (∫ y : ℝ,
          weightedMovingHeatGradientKernel eta c r x y *
            (weightedMovingHeatGrowth eta c q *
              ∫ z : ℝ,
                weightedMovingHeatMarkovKernel eta c q y z * Z z)) =
        weightedMovingHeatGrowth eta c q *
          ∫ y : ℝ, ∫ z : ℝ, J (y, z) by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [show
        (∫ z : ℝ, J (y, z)) =
          weightedMovingHeatGradientKernel eta c r x y *
            ∫ z : ℝ,
              weightedMovingHeatMarkovKernel eta c q y z * Z z by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [J]
      ring]
    ring]
  rw [hswap]
  have hkernelComp :
      weightedMovingHeatGrowth eta c q *
          (∫ z : ℝ, ∫ y : ℝ, J (y, z)) =
        ∫ z : ℝ,
          weightedMovingHeatGradientKernel eta c (r + q) x z * Z z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp [J]
    rw [integral_mul_const, ← mul_assoc]
    rw [weightedMovingHeatGradientKernel_convolution_add hr hq]
  exact hkernelComp
/-- Positive weighted heat time maps `L²` data to bounded scalar
representatives. -/
theorem weightedMovingHeatEta_l2_data_bounded
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    ∃ C : ℝ, ∀ x,
      |weightedMovingHeatEta eta c t (Z : ℝ → ℝ) x| ≤ C := by
  let C : ℝ := weightedMovingHeatGrowth eta c t *
    heatKernelLpNormClosedForm t 2 *
      (∫ y : ℝ, ‖(Z : ℝ → ℝ) y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
  refine ⟨C, fun x => ?_⟩
  have hZmem : MemLp (Z : ℝ → ℝ) (ENNReal.ofReal 2) volume := by
    simpa using (Lp.memLp Z)
  have hheat := heatSemigroup_Lp_Linfty_smoothing_abs
    (f := (Z : ℝ → ℝ)) ht Real.HolderConjugate.two_two
      (x + (c - 2 * eta) * t) hZmem
  unfold weightedMovingHeatEta weightedMovingHeatMarkovKernel
  rw [abs_mul, abs_of_pos
    (show 0 < weightedMovingHeatGrowth eta c t by
      exact Real.exp_pos _)]
  change weightedMovingHeatGrowth eta c t *
      |heatSemigroup t (Z : ℝ → ℝ)
        (x + (c - 2 * eta) * t)| ≤ C
  simpa only [C, mul_assoc] using
    (mul_le_mul_of_nonneg_left hheat
      (show 0 ≤ weightedMovingHeatGrowth eta c t by
        exact Real.exp_nonneg _))
/-- Every positive weighted heat slice of an `L²` datum is classically
spatially differentiable, with derivative given by the concrete gradient
kernel.  The proof regularizes for half the heat time, so it assumes no
pointwise bound on the original datum. -/
theorem weightedMovingHeatEta_spatial_hasDerivAt_l2_data
    {eta c t x : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    HasDerivAt (weightedMovingHeatEta eta c t (Z : ℝ → ℝ))
      (weightedMovingHeatGradientEta eta c t (Z : ℝ → ℝ) x) x := by
  let q : ℝ := t / 2
  have hq : 0 < q := half_pos ht
  obtain ⟨C, hC⟩ := weightedMovingHeatEta_l2_data_bounded
    (eta := eta) (c := c) hq Z
  have hmeas := (weightedMovingHeatEta_l2_data
    (eta := eta) (c := c) hq Z).1
  have houter := weightedMovingHeatEta_spatial_hasDerivAt_of_bounded
    (eta := eta) (c := c) (t := q) (x := x) hq hmeas hC
  convert houter using 1
  · funext y
    rw [weightedMovingHeatEta_comp_l2_data hq hq Z y]
    congr 3
    dsimp [q]
    ring
  · rw [weightedMovingHeatGradientEta_comp_l2_data hq hq Z x]
    congr 3
    dsimp [q]
    ring
/-- Differentiate an actual scalar restart when its initial weighted slice
is represented only in `L²`.  Positive heat time supplies the classical
derivative of the homogeneous leg. -/
theorem weightedMovingHeat_fullGenerator_spatial_identity_l2_data
    {eta c a r x : ℝ} {Wr Wa Wrx : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} (X₀ : WholeLineRealL2)
    (har : a < r)
    (hX₀rep : ((X₀ : ℝ → ℝ) =ᵐ[volume] Wa))
    (hrestart : ∀ z,
      Wr z = weightedMovingHeatEta eta c (r - a) Wa z +
        weightedMovingHeatValueHistory eta c a r f z)
    (hWr_deriv : HasDerivAt Wr (Wrx x) x)
    (hhistory : HasDerivAt (weightedMovingHeatValueHistory eta c a r f)
      (weightedMovingHeatGradientHistory eta c a r f x) x) :
    Wrx x = weightedMovingHeatGradientEta eta c (r - a) Wa x +
      weightedMovingHeatGradientHistory eta c a r f x := by
  have hhom₀ := weightedMovingHeatEta_spatial_hasDerivAt_l2_data
    (eta := eta) (c := c) (x := x) (sub_pos.mpr har) X₀
  have hhom : HasDerivAt (weightedMovingHeatEta eta c (r - a) Wa)
      (weightedMovingHeatGradientEta eta c (r - a) Wa x) x := by
    convert hhom₀ using 1
    · funext z
      exact (weightedMovingHeatEta_congr_ae hX₀rep z).symm
    · exact (weightedMovingHeatGradientEta_congr_ae hX₀rep x).symm
  have hright := hhom.add hhistory
  have hfun : Wr = fun z =>
      weightedMovingHeatEta eta c (r - a) Wa z +
        weightedMovingHeatValueHistory eta c a r f z := by
    funext z
    exact hrestart z
  have hrightW : HasDerivAt Wr
      (weightedMovingHeatGradientEta eta c (r - a) Wa x +
        weightedMovingHeatGradientHistory eta c a r f x) x := by
    rw [hfun]
    exact hright
  exact hWr_deriv.unique hrightW
/-- A pointwise differentiated restart identifies the concrete scalar
derivative with the full Hilbert heat-gradient candidate. -/
theorem weightedMovingHeatFullGradientCandidate_coe_ae_of_pointwise
    {eta c a r : ℝ} (har : a < r)
    {x₀ xr : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {X₀ : WholeLineRealL2} {F : ℝ → WholeLineRealL2}
    (hX₀ : (((X₀ : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] x₀))
    (hFrep : ∀ q ∈ Set.Ioc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hDint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
      volume a r)
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ℝ × ℝ => A.indicator
          (weightedMovingHeatGradientEta eta c (r - z.1) (f z.1)) z.2)
        ((volume.restrict (Set.Ioc a r)).prod volume))
    (hpoint : ∀ᵐ x ∂volume,
      xr x = weightedMovingHeatGradientEta eta c (r - a) x₀ x +
        ∫ q in a..r,
          weightedMovingHeatGradientEta eta c (r - q) (f q) x) :
    (((weightedMovingHeatFullGradientCandidate eta c a X₀ F r :
        WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] xr) := by
  have hlag : 0 < r - a := sub_pos.mpr har
  have hhom :
      (((weightedMovingHeatL2Gradient eta c (r - a) X₀ :
          WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedMovingHeatGradientEta eta c (r - a) x₀) := by
    rw [weightedMovingHeatL2Gradient_of_pos hlag]
    exact (weightedMovingHeatGradientL2CLM_coe_ae hlag X₀).trans
      (Eventually.of_forall fun x =>
        weightedMovingHeatGradientEta_congr_ae hX₀ x)
  have hduh := weightedMovingHeatL2Gradient_intervalIntegral_coe_ae
    har.le hFrep hDint hlocal
  unfold weightedMovingHeatFullGradientCandidate
  filter_upwards [Lp.coeFn_add
      (weightedMovingHeatL2Gradient eta c (r - a) X₀)
      (∫ q in a..r,
        weightedMovingHeatL2Gradient eta c (r - q) (F q)),
    hhom, hduh, hpoint] with x hadd hhomx hduhx hpointx
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hhomx, hduhx, ← hpointx]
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
/-- A square-root modulus on a set implies continuity there. -/
theorem continuousOn_of_uniform_sqrt_modulus
    {E : Type*} [NormedAddCommGroup E]
    {s : Set ℝ} {X : ℝ → E} {H : ℝ} (hH : 0 ≤ H)
    (hmod : ∀ q ∈ s, ∀ r ∈ s,
      ‖X q - X r‖ ≤ H * Real.sqrt |q - r|) :
    ContinuousOn X s := by
  intro q hq
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  have hH1 : 0 < H + 1 := by linarith
  let delta : ℝ := (eps / (H + 1)) ^ 2
  have hdelta : 0 < delta := sq_pos_of_pos (div_pos heps hH1)
  refine ⟨delta, hdelta, ?_⟩
  intro r hr hdist
  have hsqrt : Real.sqrt (dist r q) < eps / (H + 1) := by
    rw [Real.sqrt_lt' (div_pos heps hH1)]
    exact hdist
  have hbig : (H + 1) * Real.sqrt (dist r q) < eps := by
    have hmul := mul_lt_mul_of_pos_left hsqrt hH1
    have hcancel : (H + 1) * (eps / (H + 1)) = eps := by
      field_simp [hH1.ne']
    simpa only [hcancel] using hmul
  have hsmall : H * Real.sqrt (dist r q) ≤
      (H + 1) * Real.sqrt (dist r q) := by
    exact mul_le_mul_of_nonneg_right (by linarith)
      (Real.sqrt_nonneg _)
  have hm := hmod r hr q hq
  have habs : |r - q| = dist r q := by rw [Real.dist_eq]
  rw [habs] at hm
  rw [dist_eq_norm]
  exact hm.trans_lt (hsmall.trans_lt hbig)
end Chemotaxis.Paper1
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
open Chemotaxis

theorem solution
    (p : CMParams)
    {eta c a L R alpha C Kraw : ℝ}
    (haL : a < L) (hLR : L ≤ R) (hdiam : R - L ≤ 1)
    (halpha : 0 < alpha) (hC : 0 ≤ C) (hKraw : 0 ≤ Kraw)
    {W Wx f raw : ℝ → ℝ → ℝ}
    (hWa_meas : AEStronglyMeasurable (W a) volume)
    (hWa_sq : Integrable (fun x : ℝ => W a x ^ 2) volume)
    (hrestart : ∀ r ∈ Set.Icc L R, ∀ z,
      W r z = weightedMovingHeatEta eta c (r - a) (W a) z +
        weightedMovingHeatValueHistory eta c a r f z)
    (hWr_deriv : ∀ r ∈ Set.Icc L R, ∀ x,
      HasDerivAt (W r) (Wx r x) x)
    (hf_meas : ∀ q ∈ Set.Icc a R,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a R,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a R, (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hf_local : ∀ n : ℕ, ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a R, ∀ t ∈ Set.Icc a R,
        |s - t| ≤ 1 → ∀ x ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
          |f s x - f t x| ≤ H * |s - t| ^ alpha)
    (hjoint : Measurable (Function.uncurry f))
    (hraw_meas : ∀ q ∈ Set.Ioc a R,
      AEStronglyMeasurable (raw q) volume)
    (hraw_bound : ∀ q ∈ Set.Ioc a R, ∀ y, |raw q y| ≤ Kraw)
    (hfactor : ∀ q ∈ Set.Ioc a R, ∀ y,
      f q y = Real.exp (eta * y) * raw q y) :
    ∃ X : ℝ → WholeLineRealL2, ∃ BX HX : ℝ,
      0 ≤ BX ∧ 0 ≤ HX ∧
      ContinuousOn X (Set.Icc L R) ∧
      (∀ r ∈ Set.Icc L R,
        (((X r : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] Wx r)) ∧
      (∀ r ∈ Set.Icc L R,
        Integrable (fun x : ℝ => Wx r x ^ 2) volume) ∧
      (∀ r ∈ Set.Icc L R, ‖X r‖ ≤ BX) ∧
      (∀ s ∈ Set.Icc L R, ∀ t ∈ Set.Icc L R,
        ‖X s - X t‖ ≤ HX * Real.sqrt |s - t|) ∧
      (∀ s ∈ Set.Icc L R, ∀ t ∈ Set.Icc L R,
        ‖X s - X t‖ ≤ HX * |s - t| ^ forcingTimeExponent p) ∧
      ∀ s ∈ Set.Icc L R, ∀ t ∈ Set.Icc L R,
        (∫ x : ℝ, (Wx s x - Wx t x) ^ 2) ≤
          (HX * |s - t| ^ forcingTimeExponent p) ^ 2 := by
  have haR : a < R := haL.trans_le hLR
  obtain ⟨F, hFmeas, hFdata⟩ :=
    exists_wholeLineRealL2_clamped_trajectory_of_local_holder
      haR.le halpha hf_meas hf_sq hf_le hf_local
  let K : ℝ := Real.sqrt C
  have hK : 0 ≤ K := Real.sqrt_nonneg C
  have hKsq : K ^ 2 = C := by
    dsimp only [K]
    exact Real.sq_sqrt hC
  have hFrep : ∀ q ∈ Set.Icc a R,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q) :=
    fun q hq => (hFdata q hq).1
  have hFnorm : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K := by
    intro q hq
    have hsq := (hFdata q hq).2
    nlinarith [norm_nonneg (F q)]
  let X₀ : WholeLineRealL2 :=
    wholeLineRealL2Total (W a)
  have hX₀rep : ((X₀ : ℝ → ℝ) =ᵐ[volume] W a) :=
    wholeLineRealL2Total_coe_ae _ hWa_meas hWa_sq
  let X : ℝ → WholeLineRealL2 := fun r =>
    weightedMovingHeatFullGradientCandidate eta c a X₀ F r
  have hhist_meas : ∀ r ∈ Set.Icc a R,
      AEStronglyMeasurable
        (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
        (volume.restrict (Set.Icc a r)) := by
    intro r hr
    exact (weightedMovingHeatL2Gradient_history_aestronglyMeasurable
      (eta := eta) (c := c) (r := r) hFmeas).mono_measure
        Measure.restrict_le_self
  have hDint : ∀ r ∈ Set.Icc a R, IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
      volume a r := by
    intro r hr
    exact weightedMovingHeatL2Gradient_intervalIntegrable_of_uniform_norm_bound
      (eta := eta) (c := c) hr.1 hK
        (fun q hq => hFnorm q ⟨hq.1, hq.2.trans hr.2⟩)
        (hhist_meas r hr)
  have hlocalProd : ∀ r ∈ Set.Icc a R,
      ∀ A : Set ℝ, MeasurableSet A →
        (volume : Measure ℝ) A < ⊤ →
        Integrable
          (fun z : ℝ × ℝ => A.indicator
            (weightedMovingHeatGradientEta eta c (r - z.1) (f z.1)) z.2)
          ((volume.restrict (Set.Ioc a r)).prod volume) := by
    intro r hr
    exact weightedMovingHeatGradientEta_history_local_prod_integrable
      hr.1 (fun q hq => hFrep q ⟨hq.1.le, hq.2.trans hr.2⟩)
        (hDint r hr) hjoint
  have hXrep : ∀ r ∈ Set.Icc L R,
      (((X r : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] Wx r) := by
    intro r hr
    have har : a < r := haL.trans_le hr.1
    have hrAR : r ∈ Set.Icc a R := ⟨har.le, hr.2⟩
    have hhistory : ∀ x, HasDerivAt
        (weightedMovingHeatValueHistory eta c a r f)
        (weightedMovingHeatGradientHistory eta c a r f x) x := by
      intro x
      exact weightedMovingHeatValueHistory_hasDerivAt_of_exp_raw_window_l2
        (eta := eta) (c := c) (K := Kraw) har hKraw
        (fun q hq => hFrep q ⟨hq.1.le, hq.2.trans hr.2⟩)
        hjoint
        (fun q hq => hraw_meas q ⟨hq.1, hq.2.trans hr.2⟩)
        (fun q hq => hraw_bound q ⟨hq.1, hq.2.trans hr.2⟩)
        (fun q hq => hfactor q ⟨hq.1, hq.2.trans hr.2⟩)
    apply weightedMovingHeatFullGradientCandidate_coe_ae_of_pointwise
      (eta := eta) (c := c) har hX₀rep
      (fun q hq => hFrep q ⟨hq.1.le, hq.2.trans hr.2⟩)
      (hDint r hrAR) (hlocalProd r hrAR)
    exact Eventually.of_forall fun x => by
      have hx := weightedMovingHeat_fullGenerator_spatial_identity_l2_data
        (eta := eta) (c := c) (x := x) X₀ har hX₀rep
          (hrestart r hr) (hWr_deriv r hr x) (hhistory x)
      simpa only [weightedMovingHeatGradientHistory] using hx
  have hWx2 : ∀ r ∈ Set.Icc L R,
      Integrable (fun x : ℝ => Wx r x ^ 2) volume := by
    intro r hr
    exact integrable_sq_of_wholeLineRealL2_ae_eq (X r) (hXrep r hr)
  let delta : ℝ := L - a
  have hdelta : 0 < delta := sub_pos.mpr haL
  let G : ℝ := weightedMovingHeatGradientHorizonConst eta c (R - a)
  have hG : 0 ≤ G :=
    weightedMovingHeatGradientHorizonConst_nonneg eta c (R - a)
  let BX : ℝ := G * delta ^ (-(1 / 2 : ℝ)) * ‖X₀‖ +
    2 * (G * K) * Real.sqrt (R - a)
  have hBX : 0 ≤ BX := by
    dsimp only [BX]
    positivity
  have hXbound : ∀ r ∈ Set.Icc L R, ‖X r‖ ≤ BX := by
    intro r hr
    have har : a ≤ r := (haL.trans_le hr.1).le
    have hlagH : r - a ≤ R - a := by linarith [hr.2]
    have hpow : (r - a) ^ (-(1 / 2 : ℝ)) ≤
        delta ^ (-(1 / 2 : ℝ)) := by
      exact Real.rpow_le_rpow_of_nonpos hdelta
        (by dsimp only [delta]; linarith [hr.1]) (by norm_num)
    have hhom : ‖weightedMovingHeatL2Gradient eta c (r - a) X₀‖ ≤
        G * delta ^ (-(1 / 2 : ℝ)) * ‖X₀‖ := by
      calc
        ‖weightedMovingHeatL2Gradient eta c (r - a) X₀‖ ≤
            G * (r - a) ^ (-(1 / 2 : ℝ)) * ‖X₀‖ := by
          exact weightedMovingHeatL2Gradient_apply_norm_le_rpow_neg_half
            (sub_nonneg.mpr har) hlagH X₀
        _ ≤ G * delta ^ (-(1 / 2 : ℝ)) * ‖X₀‖ := by
          gcongr
    have hrAR : r ∈ Set.Icc a R := ⟨har, hr.2⟩
    have hduh : ‖∫ q in a..r,
        weightedMovingHeatL2Gradient eta c (r - q) (F q)‖ ≤
        2 * (G * K) * Real.sqrt (r - a) := by
      apply wholeLineRealL2_intervalIntegral_norm_le_sub_rpow_neg_half
        har (hDint r hrAR)
      intro q hq
      have hqAR : q ∈ Set.Icc a R := ⟨hq.1, hq.2.trans hr.2⟩
      calc
        ‖weightedMovingHeatL2Gradient eta c (r - q) (F q)‖ ≤
            G * (r - q) ^ (-(1 / 2 : ℝ)) * ‖F q‖ := by
          exact weightedMovingHeatL2Gradient_apply_norm_le_rpow_neg_half
            (sub_nonneg.mpr hq.2) (by linarith [hq.1, hr.2]) (F q)
        _ ≤ G * (r - q) ^ (-(1 / 2 : ℝ)) * K := by
          exact mul_le_mul_of_nonneg_left (hFnorm q hqAR)
            (mul_nonneg hG (Real.rpow_nonneg (sub_nonneg.mpr hq.2) _))
        _ = (G * K) * (r - q) ^ (-(1 / 2 : ℝ)) := by ring
    have hsqrt : Real.sqrt (r - a) ≤ Real.sqrt (R - a) :=
      Real.sqrt_le_sqrt hlagH
    unfold X weightedMovingHeatFullGradientCandidate
    calc
      ‖weightedMovingHeatL2Gradient eta c (r - a) X₀ +
          ∫ q in a..r,
            weightedMovingHeatL2Gradient eta c (r - q) (F q)‖ ≤
          ‖weightedMovingHeatL2Gradient eta c (r - a) X₀‖ +
            ‖∫ q in a..r,
              weightedMovingHeatL2Gradient eta c (r - q) (F q)‖ :=
        norm_add_le _ _
      _ ≤ G * delta ^ (-(1 / 2 : ℝ)) * ‖X₀‖ +
          2 * (G * K) * Real.sqrt (r - a) := add_le_add hhom hduh
      _ ≤ G * delta ^ (-(1 / 2 : ℝ)) * ‖X₀‖ +
          2 * (G * K) * Real.sqrt (R - a) := by gcongr
      _ = BX := rfl
  let rho : ℝ := min (delta / 2) 1
  have hrho : 0 < rho := by
    dsimp only [rho]
    exact lt_min (half_pos hdelta) zero_lt_one
  let HX₀ : ℝ :=
    weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
          delta ^ (-(3 / 2 : ℝ)) * ‖X₀‖ +
      5 * weightedMovingHeatGradientHorizonConst eta c (R - a) * K +
      2 * weightedMovingHeatGradientTimeHorizonConst eta c (R - a) * K
  have hRa : 0 ≤ R - a := sub_nonneg.mpr haR.le
  have hGT : 0 ≤
      weightedMovingHeatGradientTimeHorizonConst eta c (R - a) :=
    weightedMovingHeatGradientTimeHorizonConst_nonneg hRa
  have hHX₀ : 0 ≤ HX₀ := by
    dsimp only [HX₀]
    have hterm₁ : 0 ≤
        weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
            delta ^ (-(3 / 2 : ℝ)) * ‖X₀‖ :=
      mul_nonneg (mul_nonneg hGT (Real.rpow_nonneg hdelta.le _)) (norm_nonneg X₀)
    have hterm₂ : 0 ≤
        5 * weightedMovingHeatGradientHorizonConst eta c (R - a) * K :=
      mul_nonneg (mul_nonneg (by positivity) hG) hK
    have hterm₃ : 0 ≤
        2 * weightedMovingHeatGradientTimeHorizonConst eta c (R - a) * K :=
      mul_nonneg (mul_nonneg (by positivity) hGT) hK
    exact add_nonneg (add_nonneg hterm₁ hterm₂) hterm₃
  have hlocalX : ∀ s ∈ Set.Icc L R, ∀ t ∈ Set.Icc L R,
      s < t → t - s ≤ rho →
      ‖X t - X s‖ ≤ HX₀ * Real.sqrt (t - s) := by
    intro s hs t ht hst hstep
    have hsInterior : a + delta ≤ s := by
      dsimp only [delta]
      linarith [hs.1]
    have hraw :=
      weightedMovingHeatFullGradientCandidate_sub_norm_le_sqrt_of_history_measurable
        (eta := eta) (c := c) (a := a) (R := R)
        (s := s) (t := t) (delta := delta) (K := K)
        hdelta hK haR hsInterior hst.le ht.2 (sub_pos.mpr hst)
        (by simpa only [rho] using hstep) X₀ hFnorm hhist_meas
    have hpow3 : (s - a) ^ (-(3 / 2 : ℝ)) ≤
        delta ^ (-(3 / 2 : ℝ)) := by
      exact Real.rpow_le_rpow_of_nonpos hdelta
        (by dsimp only [delta]; linarith [hs.1]) (by norm_num)
    have hfirst :
        weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
            (s - a) ^ (-(3 / 2 : ℝ)) * ‖X₀‖ ≤
          weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
            delta ^ (-(3 / 2 : ℝ)) * ‖X₀‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow3 hGT) (norm_nonneg X₀)
    have hcoef :
        (weightedMovingHeatGradientTimeHorizonConst eta c (R - a) *
            (s - a) ^ (-(3 / 2 : ℝ)) * ‖X₀‖ +
          5 * weightedMovingHeatGradientHorizonConst eta c (R - a) * K +
          2 * weightedMovingHeatGradientTimeHorizonConst eta c (R - a) * K)
          ≤ HX₀ := by
      dsimp only [HX₀]
      linarith
    exact hraw.trans (mul_le_mul_of_nonneg_right hcoef
      (Real.sqrt_nonneg _))
  obtain ⟨HX, hHX, hXsqrt⟩ :=
    exists_uniform_sqrt_holder_of_local_and_bound
      hrho hHX₀ hBX hXbound hlocalX
  have hXcont : ContinuousOn X (Set.Icc L R) :=
    continuousOn_of_uniform_sqrt_modulus hHX hXsqrt
  have hXpower : ∀ s ∈ Set.Icc L R, ∀ t ∈ Set.Icc L R,
      ‖X s - X t‖ ≤ HX * |s - t| ^ forcingTimeExponent p :=
    uniform_forcingExponent_holder_of_sqrt_holder p hdiam hHX hXsqrt
  have hWx_diff_bound : ∀ s ∈ Set.Icc L R, ∀ t ∈ Set.Icc L R,
      (∫ x : ℝ, (Wx s x - Wx t x) ^ 2) ≤
        (HX * |s - t| ^ forcingTimeExponent p) ^ 2 := by
    intro s hs t ht
    exact wholeLineIntegral_sub_sq_le_of_norm_sub_le
      (X s) (X t) (hXrep s hs) (hXrep t ht)
      (mul_nonneg hHX (Real.rpow_nonneg (abs_nonneg (s - t)) _))
      (hXpower s hs t ht)
  exact ⟨X, BX, HX, hBX, hHX, hXcont, hXrep, hWx2, hXbound,
    hXsqrt, hXpower, hWx_diff_bound⟩
