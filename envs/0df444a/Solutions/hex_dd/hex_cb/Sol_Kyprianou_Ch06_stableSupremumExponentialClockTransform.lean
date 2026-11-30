-- Prove2me | solution 1 for Kyprianou.Ch06.stableSupremumExponentialClockTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:15:58.307142+00:00
-- url     : https://prove2.me/submissions/a7a54a9b-bb65-4aa4-856a-9a503d8178bf

import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Theorems.hex_8e.hex_cb.Thm_AvramDividend_Classical_levy_positive_root_true_exp_clock_supremum_full_law_ws01d
import Theorems.hex_20.hex_dd.Thm_AvramDividend_Classical_runningSup_continuous_actual
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_ec.hex_fe.Thm_AvramDividend_Classical_levy_runningSup_joint_time_path_measurable
import Theorems.hex_b9.hex_1d.Thm_Kyprianou_Ch06_gammaRealMomentGeneratingFunction
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06 AvramDividend.Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
theorem solution
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (alpha : ℝ) (ha : 0 < alpha)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : ℝ), 0 ≤ lambda →
      (∫ w, Real.exp (lambda * X t w) ∂P) =
        Real.exp ((t : ℝ) * lambda ^ alpha))
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hneg : nu (Ici (0 : ℝ)) = 0)
    (theta : ℝ) (htheta : 0 ≤ theta) :
    let f := fun t : ℝ => ∫ w, Real.exp (-theta * runningMaximum X t.toNNReal w) ∂P
    Continuous f ∧ (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧
      ∀ p : ℝ, 0 < p →
        (∫ t, f t ∂expMeasure p) = p ^ (1 / alpha) / (p ^ (1 / alpha) + theta) := by
  dsimp only
  let Y : NNReal → NullMeasurableSpace Omega P → ℝ := fun t w => X t w
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hId : @Measurable (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) := fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) P.completion = P := by
    ext A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hY : IsRealLevyProcess P.completion Y := by
    refine ⟨fun t _ hs => ((hX.1 t) hs).nullMeasurableSet, hX.2.1, ?_, hX.2.2.2.1, hX.2.2.2.2⟩
    intro s t
    have hm (f : Omega → ℝ) (hf : Measurable f) :
        P.completion.map (fun w : NullMeasurableSpace Omega P => f w) = P.map f := by
      ext A hA
      have hfc : Measurable (fun w : NullMeasurableSpace Omega P => f w) :=
        fun _ hs => (hf hs).nullMeasurableSet
      rw [Measure.map_apply hfc hA, Measure.map_apply hf hA]
      rfl
    change P.completion.map (fun w : NullMeasurableSpace Omega P => X (s+t) w - X s w) =
      P.completion.map (fun w : NullMeasurableSpace Omega P => X t w)
    exact (hm (fun w : Omega => X (s+t) w - X s w)
      ((hX.1 (s+t)).sub (hX.1 s))).trans
      ((hX.2.2.1 s t).trans (hm (X t) (hX.1 t)).symm)
  have hYC : IsLevyKhintchineTriplet P.completion Y b sigma2 nu := by
    refine ⟨hTriplet.1, hTriplet.2.1, hTriplet.2.2.1, ?_⟩
    intro t theta
    have ht := hX.1 t
    have hm : Measurable (fun w : Omega =>
        Complex.exp (Complex.I * (↑(theta * X t w) : ℂ))) := by
      fun_prop
    have hi := integral_map hId.aemeasurable
      (show AEStronglyMeasurable (fun w : Omega =>
        Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)))
        (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
          (fun w => w) P.completion) from
          hm.aestronglyMeasurable)
    rw [hmap] at hi
    change (∫ w : NullMeasurableSpace Omega P,
      Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P.completion) = _
    rw [← hi]
    exact hTriplet.2.2.2 t theta
  obtain ⟨F,L,hEq,hb,hSig,hNu⟩ :=
    Kyprianou.Ch06.Bridges.spectrallyNegativeSourceToAvram
      P.completion Y b sigma2 nu hY hYC hneg
  have hsup : ∀ᵐ w ∂P.completion, ∀ t : NNReal,
      runningMaximum X t w = runningSup L t w := by
    filter_upwards [hEq] with w hw
    intro t
    rw [(runningSup_eq_rawSup_nonneg L t w).1]
    unfold runningMaximum
    change sSup ((fun u : NNReal => X u w) '' Icc 0 t) =
      sSup (range (fun u : Icc (0 : NNReal) t => L.X u.val w))
    congr 1
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,hw u⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.property,(hw u.val).symm⟩
  let g (t : ℝ) (w : NullMeasurableSpace Omega P) :=
    Real.exp (-theta * runningSup L t.toNNReal w)
  have hgm : Measurable (fun z : ℝ × NullMeasurableSpace Omega P => g z.1 z.2) := by
    exact (measurable_const.mul ((levy_runningSup_joint_time_path_measurable L).comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))).exp
  have hgpos (t : ℝ) (w : NullMeasurableSpace Omega P) : 0 ≤ g t w :=
    (Real.exp_pos _).le
  have hgub (t : ℝ) (w : NullMeasurableSpace Omega P) : g t w ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr htheta) (runningSup_eq_rawSup_nonneg L _ _).2)
  have hfm (t : ℝ) : AEMeasurable
      (fun w : Omega => Real.exp (-theta * runningMaximum X t.toNNReal w)) P := by
    have hgC : Measurable (g t) := hgm.comp (measurable_const.prodMk measurable_id)
    exact (show NullMeasurable (fun w : Omega => g t w) P from hgC).aemeasurable.congr
      (hsup.mono fun w hw => by simp [g,hw])
  have htransfer (t : ℝ) :
      (∫ w : Omega, Real.exp (-theta * runningMaximum X t.toNNReal w) ∂P) =
        ∫ w, g t w ∂P.completion := by
    have hm : AEStronglyMeasurable
        (fun w : Omega => Real.exp (-theta * runningMaximum X t.toNNReal w))
        (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
          (fun w => w) P.completion) := by
      rw [hmap]
      exact (hfm t).aestronglyMeasurable
    have hi := integral_map hId.aemeasurable hm
    rw [hmap] at hi
    exact hi.trans (integral_congr_ae (hsup.mono fun w hw => by simp [g,hw]))
  have hgc : Continuous (fun t : ℝ => ∫ w, g t w ∂P.completion) := by
    apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
    · intro t
      exact (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · intro t
      exact Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hgpos t w)]
        exact hgub t w
    · exact integrable_const 1
    · exact Eventually.of_forall fun w =>
        Real.continuous_exp.comp (continuous_const.mul
          ((runningSup_continuous_actual L w).comp continuous_real_toNNReal))
  refine ⟨?_,?_,?_⟩
  · simp_rw [htransfer]
    exact hgc
  · intro t
    rw [htransfer]
    constructor
    · exact integral_nonneg (hgpos t)
    · have hi : Integrable (g t) P.completion :=
        Integrable.of_bound (hgm.comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs,abs_of_nonneg (hgpos t w)]
            exact hgub t w)
      simpa using integral_mono hi (integrable_const (1 : ℝ)) (hgub t)
  intro p hp
  let r := p ^ (1 / alpha)
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have hpsi : L.ψ r = p := by
    have he := (L.laplace 1 r hr.le).2
    have hm : Measurable (fun w : Omega => Real.exp (r * X 1 w)) :=
      measurable_const.mul (hX.1 1) |>.exp
    have hi := integral_map hId.aemeasurable
      (show AEStronglyMeasurable (fun w : Omega => Real.exp (r * X 1 w))
        (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
          (fun w => w) P.completion) from hmap ▸ hm.aestronglyMeasurable)
    rw [hmap] at hi
    have heq : (∫ w, Real.exp (r * L.X 1 w) ∂P.completion) =
        ∫ w : Omega, Real.exp (r * X 1 w) ∂P := by
      rw [hi]
      apply integral_congr_ae
      filter_upwards [hEq] with w hw
      change Real.exp (r * L.X 1 w) = Real.exp (r * Y 1 w)
      rw [hw 1]
    rw [heq,hStable 1 r hr.le] at he
    have h := Real.exp_injective he
    simp at h
    have hrpow : r ^ alpha = p := by
      dsimp [r]
      rw [← Real.rpow_mul hp.le, show 1 / alpha * alpha = 1 by field_simp, Real.rpow_one]
    simpa [SpectrallyNegativeLevy.ψ,hrpow] using h.symm
  let _ : IsProbabilityMeasure (expMeasure p) := isProbabilityMeasure_expMeasure hp
  have hprod : Integrable
      (fun z : NullMeasurableSpace Omega P × ℝ => g z.2 z.1)
      (P.completion.prod (expMeasure p)) := by
    apply Integrable.of_bound (hgm.comp measurable_swap).aestronglyMeasurable 1
    exact Eventually.of_forall fun z => by
      change ‖g z.2 z.1‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (hgpos _ _)]
      exact hgub _ _
  have hmaplaw := levy_positive_root_true_exp_clock_supremum_full_law_ws01d L p hp r hr hpsi
  have hmapint : (∫ y : ℝ, Real.exp (-theta*y) ∂
      Measure.map (fun z : NullMeasurableSpace Omega P × ℝ =>
        runningSup L z.2.toNNReal z.1) (P.completion.prod (expMeasure p))) =
      ∫ z : NullMeasurableSpace Omega P × ℝ, g z.2 z.1 ∂
        P.completion.prod (expMeasure p) :=
    integral_map (μ := P.completion.prod (expMeasure p))
    ((levy_runningSup_joint_time_path_measurable L).comp
      ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)).aemeasurable
    (show AEStronglyMeasurable (fun y : ℝ => Real.exp (-theta * y)) _ from
      (measurable_const.mul measurable_id).exp.aestronglyMeasurable)
  simp_rw [htransfer]
  rw [← integral_prod_symm _ hprod, ← hmapint, hmaplaw]
  change mgf id (gammaMeasure 1 r) (-theta) = _
  rw [(Kyprianou.Ch06.gammaRealMomentGeneratingFunction 1 r (by norm_num) hr
    (-theta) (by linarith)).2, Real.rpow_one,sub_neg_eq_add]
