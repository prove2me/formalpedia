-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.exponentialJointKernelGenericTransportV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:57:03.907895+00:00
-- url     : https://prove2.me/submissions/26ceed99-5cfd-4325-be41-693b19836d79

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Construct the signed exponential-time joint kernel from a jointly measurable process. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (Y : Real → Omega → Real)
    (p : Real) (hp : 0 < p)
    (hy : Measurable (fun q : Real × Omega => Y q.1 q.2))
    (hzero : ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))), P {w | Y r w = 0} = 0)
    (hsmall : (∫⁻ r in Ioi (0 : Real), ∫⁻ w,
      ENNReal.ofReal (Real.exp (-p*r)/r * min 1 (r + |Y r w|)) ∂P ∂volume) < ⊤)
    :
    ∃ J : Measure (NNReal × Real),
      J {z | z.2 = 0} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) J ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I *
        (↑(v*(z.1 : Real)+t*z.2) : Complex))-1) J) ∧
      (∀ (v t : Real) (S : Set Real), MeasurableSet S →
        (∫ z, Complex.exp (Complex.I *
          (↑(v*(z.1 : Real)+t*z.2) : Complex))-1 ∂J.restrict {z | z.2 ∈ S}) =
        ∫ r in Ioi (0 : Real), ∫ w,
          {w | Y r w ∈ S}.indicator (fun w =>
            (Complex.exp (Complex.I * (↑(v*r+t*Y r w) : Complex))-1) *
              Complex.exp (↑(-p*r) : Complex)/(↑r : Complex)) w ∂P ∂volume) ∧
      (∀ (f : NNReal × Real → Complex) (S : Set Real), Measurable f →
        MeasurableSet S → Integrable f (J.restrict {z | z.2 ∈ S}) →
        (∫ z in {z | z.2 ∈ S}, f z ∂J) =
          ∫ r in Ioi (0 : Real), ∫ w,
            {w | Y r w ∈ S}.indicator (fun w =>
              f (r.toNNReal,Y r w) *
                Complex.exp (↑(-p*r) : Complex)/(↑r : Complex)) w ∂P ∂volume) := by
  classical
  let V := (volume : Measure Real).restrict (Ioi 0)
  let B := V.prod P
  let D (q : Real × Omega) : NNReal := (Real.exp (-p*q.1)/q.1).toNNReal
  let H (q : Real × Omega) : NNReal × Real := (q.1.toNNReal,Y q.1 q.2)
  let W := B.withDensity (fun q => (D q : ENNReal))
  let J := W.map H
  let m (z : NNReal × Real) := min 1 ((z.1 : Real) + |z.2|)
  let F (v t : Real) (z : NNReal × Real) := Complex.exp (Complex.I *
    (↑(v*(z.1 : Real)+t*z.2) : Complex))-1
  have hD : Measurable D := by unfold D; fun_prop
  have hH : Measurable H := measurable_fst.real_toNNReal.prodMk hy
  have hm : Measurable m := by unfold m; fun_prop
  have hF (v t : Real) : Measurable (F v t) := by unfold F; fun_prop
  have hpB : ∀ᵐ q ∂B, 0 < q.1 := by
    rw [show B = ((volume : Measure Real).prod P).restrict (Ioi 0 ×ˢ univ) by
      dsimp [B,V]; rw [← Measure.prod_restrict,Measure.restrict_univ]]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
    exact hq.1
  have hm0 (z : NNReal × Real) : 0 ≤ m z := le_min zero_le_one
    (add_nonneg z.1.2 (abs_nonneg _))
  have hmJ : Integrable m J := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hm0 _)]
    change (∫⁻ z, ENNReal.ofReal (m z) ∂W.map H) < ⊤
    have hmap := lintegral_map (μ := W) (f := fun z => ENNReal.ofReal (m z))
      (g := H) (ENNReal.measurable_ofReal.comp hm) hH
    rw [hmap]
    have hdens := lintegral_withDensity_eq_lintegral_mul B
      (f := fun q => (D q : ENNReal)) hD.coe_nnreal_ennreal
      (g := fun q => ENNReal.ofReal (m (H q)))
      (ENNReal.measurable_ofReal.comp (hm.comp hH))
    rw [show W = B.withDensity (fun q => (D q : ENNReal)) from rfl,hdens]
    change (∫⁻ q, (D q : ENNReal)*ENNReal.ofReal (m (H q)) ∂B) < ⊤
    have he : (∫⁻ q, (D q : ENNReal)*ENNReal.ofReal (m (H q)) ∂B) =
        ∫⁻ q, ENNReal.ofReal (Real.exp (-p*q.1)/q.1 *
          min 1 (q.1 + |Y q.1 q.2|)) ∂B := by
      apply lintegral_congr_ae
      filter_upwards [hpB] with q hq
      have hd : 0 ≤ Real.exp (-p*q.1)/q.1 := div_nonneg (Real.exp_pos _).le hq.le
      rw [ENNReal.ofReal_mul hd]
      have hDq : (D q : ENNReal) = ENNReal.ofReal (Real.exp (-p*q.1)/q.1) := rfl
      rw [hDq]
      simp [m,H,Real.coe_toNNReal _ hq.le]
    rw [he,lintegral_prod _ (by exact
      (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable)]
    exact hsmall
  have hzJ : J {z | z.2 = 0} = 0 := by
    change W.map H {z | z.2 = 0} = 0
    rw [Measure.map_apply hH (measurableSet_eq_fun measurable_snd measurable_const)]
    have hS : MeasurableSet {q : Real × Omega | Y q.1 q.2 = 0} :=
      measurableSet_eq_fun hy measurable_const
    have hzB : B {q | Y q.1 q.2 = 0} = 0 := by
      rw [Measure.prod_apply hS]
      exact lintegral_eq_zero_of_ae_eq_zero hzero
    change W {q | Y q.1 q.2 = 0} = 0
    rw [withDensity_apply _ hS]
    rw [Measure.restrict_eq_zero.mpr hzB,lintegral_zero_measure]
  have hbound (v t : Real) (z : NNReal × Real) :
      ‖F v t z‖ ≤ (2*(1 + |v| + |t|))*m z := by
    let a := v*(z.1 : Real)+t*z.2
    let R := (z.1 : Real) + |z.2|
    let K := 1 + |v| + |t|
    have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg v,abs_nonneg t]
    have ha : |a| ≤ K * R := by
      dsimp [a,R]
      calc
        _ ≤ |v * (z.1 : Real)| + |t * z.2| := abs_add_le _ _
        _ = |v| * (z.1 : Real) + |t| * |z.2| := by
          simp only [abs_mul,abs_of_nonneg (show 0 ≤ (z.1 : Real) from z.1.2)]
        _ ≤ K * (z.1 : Real) + K * |z.2| := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [abs_nonneg t]) z.1.2
          · exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [abs_nonneg v]) (abs_nonneg _)
        _ = _ := by ring
    have htwo : ‖F v t z‖ ≤ 2 := by
      change ‖Complex.exp (Complex.I*(a : Complex))-1‖ ≤ 2
      calc
        _ ≤ ‖Complex.exp (Complex.I*(a : Complex))‖ + ‖(1 : Complex)‖ := norm_sub_le _ _
        _ = 2 := by simp [Complex.norm_exp,Complex.mul_re]; norm_num
    have hlin : ‖F v t z‖ ≤ 2 * |a| := by
      by_cases h : |a| ≤ 1
      · have hn : ‖Complex.I*(a : Complex)‖ = |a| := by simp [Real.norm_eq_abs]
        have hh := Complex.norm_exp_sub_one_le (show ‖Complex.I*(a : Complex)‖ ≤ 1 by rwa [hn])
        rwa [hn] at hh
      · linarith
    change ‖F v t z‖ ≤ (2*K)*min 1 R
    by_cases h : R ≤ 1
    · rw [min_eq_right h]; linarith
    · rw [min_eq_left (le_of_not_ge h)]; linarith
  have hFJ (v t : Real) : Integrable (F v t) J := (hmJ.const_mul (2*(1 + |v| + |t|))).mono'
    (hF v t).aestronglyMeasurable (Eventually.of_forall (hbound v t))
  have hgen (f : NNReal × Real → Complex) (S : Set Real) (hf : Measurable f)
      (hS : MeasurableSet S) (hi : Integrable f (J.restrict {z | z.2 ∈ S})) :
      (∫ z in {z | z.2 ∈ S}, f z ∂J) =
        ∫ r in Ioi (0 : Real), ∫ w,
          {w | Y r w ∈ S}.indicator (fun w =>
            f (r.toNNReal,Y r w) *
              Complex.exp (↑(-p*r) : Complex)/(↑r : Complex)) w ∂P ∂volume := by
    let G : (NNReal × Real) → Complex := {z | z.2 ∈ S}.indicator f
    have hGS : MeasurableSet {z : NNReal × Real | z.2 ∈ S} := measurable_snd hS
    have hG : Measurable G := hf.indicator hGS
    have hGi : Integrable G J := (integrable_indicator_iff hGS).mpr hi
    have hcomp : Integrable (G ∘ H) W :=
      (integrable_map_measure hG.aestronglyMeasurable hH.aemeasurable).mp hGi
    have hweighted : Integrable (fun q => D q • (G (H q))) B :=
      (integrable_withDensity_iff_integrable_smul hD).mp hcomp
    change (∫ z in {z | z.2 ∈ S}, f z ∂J) = _
    rw [← integral_indicator hGS]
    change (∫ z, G z ∂W.map H) = _
    rw [integral_map hH.aemeasurable hG.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul hD,
      integral_prod _ hweighted]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    apply integral_congr_ae
    filter_upwards [] with w
    have hr0 : 0 < r := hr
    have hd : 0 ≤ Real.exp (-p*r)/r := div_nonneg (Real.exp_pos _).le hr0.le
    have hcoe : (r.toNNReal : Real) = r := Real.coe_toNNReal _ hr0.le
    by_cases h : Y r w ∈ S
    · have hDr : (D (r,w) : Real) = Real.exp (-p*r)/r := Real.coe_toNNReal _ hd
      change D (r,w) • G (H (r,w)) = _
      have hmem : H (r,w) ∈ {z : NNReal × Real | z.2 ∈ S} := h
      have hmemw : w ∈ {w | Y r w ∈ S} := h
      rw [show G (H (r,w)) = f (H (r,w)) from Set.indicator_of_mem hmem _,
        Set.indicator_of_mem hmemw]
      change ((D (r,w) : Real) : Complex) * f (H (r,w)) = _
      rw [hDr,Complex.ofReal_div,Complex.ofReal_exp]
      simp only [H]
      ring
    · simp [G,H,Set.indicator_of_notMem,h]
  refine ⟨J,hzJ,hmJ,hFJ,?_,hgen⟩
  intro v t S hS
  have hh := hgen (F v t) S (hF v t) hS (hFJ v t).integrableOn
  apply hh.trans
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  apply integral_congr_ae
  filter_upwards [] with w
  have hcoe : (r.toNNReal : Real) = r := Real.coe_toNNReal _ (show 0 < r from hr).le
  simp [F,hcoe]
