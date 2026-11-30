-- Prove2me | solution 1 for Kyprianou.Ch06.strictPassageClockIdentityComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:44:43.742458+00:00
-- url     : https://prove2.me/submissions/36accbc0-7073-4942-9d50-ff5e9c8c2830

import Theorems.hex_98.hex_28.Thm_Kyprianou_Ch06_strictPassageProductClockRegeneration
import Theorems.hex_e2.hex_ee.Thm_Kyprianou_Ch06_strictPassageStoppedStateInterface
import Theorems.hex_59.hex_00.Thm_Kyprianou_Ch06_independentExponentialClockCoordinateLaw
import Theorems.hex_d6.hex_7c.Thm_Kyprianou_Ch06_canonicalPathMeasurablePrefixSupremum
import Theorems.hex_6a.hex_3a.Thm_Kyprianou_Ch06_randomPositiveTimeMaximumMeasurable
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- Strict-passage regeneration at an independent clock on a complete probability space. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hzero : ∀ w, X 0 w = 0)
    (e : Omega → NNReal) (he : Measurable e)
    (p beta x : ℝ) (hp : 0 < p) (hb : 0 ≤ beta)
    (hLaw : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t:ℝ))))
    (hInd : ∀ (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    (∫ w, let tau := firstEntranceTime X 0 (Ioi x) w
      if tau = ⊤ then 0 else Real.exp (-p * (((tau.untopD 0 : NNReal):ℝ)) -
        beta * X (tau.untopD 0) w) ∂P) =
      (∫ w, if x < runningMaximum X (e w) w
        then Real.exp (-beta * runningMaximum X (e w) w) else 0 ∂P) /
      (∫ w, Real.exp (-beta * runningMaximum X (e w) w) ∂P) := by
  classical
  let tau := firstEntranceTime X 0 (Ioi x)
  let U : Omega → NNReal × ℝ := fun w => ((tau w).untopD 0,
    if tau w = ⊤ then 0 else X ((tau w).untopD 0) w)
  let V : Omega → NNReal → ℝ := fun w u =>
    X ((tau w).untopD 0 + u) w - X ((tau w).untopD 0) w
  obtain ⟨htau,hU,hV,hJoint⟩ := strictPassageStoppedStateInterface P X hX hzero x
  have hCad := Kyprianou.Ch06.Bridges.genericCadlag P X hX.2.2.2.2
  have hpath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) := by
    filter_upwards [hCad,hX.2.2.2.2] with w hc hr
    exact ⟨hzero w,fun t => (hr t).1,fun t => by
      simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun s => X s w) hc 1 t⟩
  have hpass (w : Omega) : tau w = sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
      {u | 0 < u ∧ x < X u w}) := by simp only [tau,firstEntranceTime,zero_add,mem_Ioi]
  have hUeq (w : Omega) (hw : tau w ≠ ⊤) :
      U w = ((tau w).untopD 0,X ((tau w).untopD 0) w) := by simp [U,hw]
  have hregen := strictPassageProductClockRegeneration P X hX.1 hpath p beta x hp
    tau htau hpass U hU hUeq V hV (Eventually.of_forall (fun _ _ => rfl)) hJoint
  let Q := expMeasure p
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure hp
  have hMap := independentExponentialClockCoordinateLaw P X hX.1 p hp e he
    (fun t => by rw [hLaw t,ENNReal.toReal_ofReal (Real.exp_pos _).le]) hInd
  obtain ⟨S,hS,hSeq⟩ := canonicalPathMeasurablePrefixSupremum
  let path : Omega → NNReal → ℝ := fun w t => X t w
  let L (z : NNReal × (NNReal → ℝ)) := (S z).toReal
  have hL : Measurable L := hS.ennreal_toReal
  let G (z : NNReal × (NNReal → ℝ)) := ENNReal.ofReal (Real.exp (-beta * L z))
  have hG : Measurable G := ((measurable_const.mul hL).exp).ennreal_ofReal
  let H (z : NNReal × (NNReal → ℝ)) := if x < L z then G z else 0
  have hH : Measurable H := Measurable.ite (measurableSet_lt measurable_const hL) hG measurable_const
  let F (z : Omega × ℝ) := (z.2.toNNReal,path z.1)
  let E (w : Omega) := (e w,path w)
  have hpm : Measurable path := measurable_pi_lambda _ hX.1
  have hF : Measurable F := (continuous_real_toNNReal.measurable.comp measurable_snd).prodMk
    (hpm.comp measurable_fst)
  have hE : Measurable E := he.prodMk hpm
  have hTr (K : NNReal × (NNReal → ℝ) → ENNReal) (hK : Measurable K) :
      (∫⁻ z, K (F z) ∂P.prod Q) = ∫⁻ w, K (E w) ∂P := by
    rw [← lintegral_map hK hF,← hMap,lintegral_map hK hE]
  have hmax (w : Omega) (h : ∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) (t : NNReal) :
      0 ≤ runningMaximum X t w := by
    rw [runningMaximum,← hzero w]
    exact le_csSup (h t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have heq (w : Omega) (hr : ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
      (h : ∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) (t : NNReal) :
      L (t,path w) = runningMaximum X t w := by
    dsimp only [L,path]
    rw [hSeq _ (hzero w) hr h]
    change (ENNReal.ofReal (runningMaximum X t w)).toReal = _
    exact ENNReal.toReal_ofReal (hmax w h t)
  have hGood : ∀ᵐ z ∂P.prod Q, X 0 z.1 = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s z.1) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s z.1) '' Icc 0 t)) :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae hpath
  have hG1 : (∫⁻ z : Omega × ℝ, ENNReal.ofReal (Real.exp (-beta *
      runningMaximum X z.2.toNNReal z.1)) ∂P.prod Q) = ∫⁻ w, G (E w) ∂P := by
    rw [← hTr G hG]
    apply lintegral_congr_ae
    filter_upwards [hGood] with z hz
    dsimp only [G,F]
    rw [heq z.1 hz.2.1 hz.2.2]
  have hH1 : (∫⁻ z : Omega × ℝ, if x < runningMaximum X z.2.toNNReal z.1 then
      ENNReal.ofReal (Real.exp (-beta * runningMaximum X z.2.toNNReal z.1)) else 0
      ∂P.prod Q) = ∫⁻ w, H (E w) ∂P := by
    rw [← hTr H hH]
    apply lintegral_congr_ae
    filter_upwards [hGood] with z hz
    dsimp only [H,G,F]
    rw [heq z.1 hz.2.1 hz.2.2]
  have hG2 : (∫⁻ w, G (E w) ∂P) =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-beta * runningMaximum X (e w) w)) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hpath] with w hw
    dsimp only [G,E]
    rw [heq w hw.2.1 hw.2.2]
  have hH2 : (∫⁻ w, H (E w) ∂P) =
      ∫⁻ w, if x < runningMaximum X (e w) w then
        ENNReal.ofReal (Real.exp (-beta * runningMaximum X (e w) w)) else 0 ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hpath] with w hw
    dsimp only [H,G,E]
    rw [heq w hw.2.1 hw.2.2]
  change (∫⁻ z : Omega × ℝ, if x < runningMaximum X z.2.toNNReal z.1 then
    ENNReal.ofReal (Real.exp (-beta * runningMaximum X z.2.toNNReal z.1)) else 0 ∂P.prod Q) =
    (∫⁻ w, if tau w = ⊤ then 0 else ENNReal.ofReal (Real.exp (-p * (((tau w).untopD 0 : NNReal):ℝ) - beta * X ((tau w).untopD 0) w)) ∂P) *
    (∫⁻ z : Omega × ℝ, ENNReal.ofReal (Real.exp (-beta * runningMaximum X z.2.toNNReal z.1)) ∂P.prod Q) at hregen
  rw [hH1,hH2,hG1,hG2] at hregen
  have hEm : AEMeasurable (fun w => runningMaximum X (e w) w) P := by
    refine (hL.comp hE).aemeasurable.congr ?_
    filter_upwards [hpath] with w hw
    exact heq w hw.2.1 hw.2.2 _
  let a (w : Omega) := if tau w = ⊤ then (0:ℝ) else
    Real.exp (-p * (((tau w).untopD 0 : NNReal):ℝ) - beta * X ((tau w).untopD 0) w)
  let b (w : Omega) := if x < runningMaximum X (e w) w then
    Real.exp (-beta * runningMaximum X (e w) w) else 0
  let c (w : Omega) := Real.exp (-beta * runningMaximum X (e w) w)
  have ha : Measurable a := by
    have he' : a = fun w => if tau w = ⊤ then 0 else
        Real.exp (-p * (U w).1 - beta * (U w).2) := by
      funext w
      by_cases ht : tau w = ⊤ <;> simp [a,U,ht]
    rw [he']
    exact Measurable.ite (htau (measurableSet_singleton ⊤)) measurable_const
      (((measurable_const.mul (NNReal.continuous_coe.measurable.comp (measurable_fst.comp hU))).sub
        (measurable_const.mul (measurable_snd.comp hU))).exp)
  have hc : AEMeasurable c P := (aemeasurable_const.mul hEm).exp
  have hb' : AEMeasurable b P := by
    have hm : Measurable (fun w : Omega => if x < L (E w) then Real.exp (-beta * L (E w)) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (hL.comp hE))
        ((measurable_const.mul (hL.comp hE)).exp) measurable_const
    refine hm.aemeasurable.congr ?_
    filter_upwards [hpath] with w hw
    dsimp only [b,E]
    rw [heq w hw.2.1 hw.2.2]
  have ha0 : 0 ≤ᵐ[P] a := Eventually.of_forall (fun w => by dsimp [a]; split_ifs <;> positivity)
  have hb0 : 0 ≤ᵐ[P] b := Eventually.of_forall (fun w => by dsimp [b]; split_ifs <;> positivity)
  have hc0 : 0 ≤ᵐ[P] c := Eventually.of_forall (fun _ => Real.exp_pos _ |>.le)
  have haI := integral_eq_lintegral_of_nonneg_ae ha0 ha.aestronglyMeasurable
  have hbI := integral_eq_lintegral_of_nonneg_ae hb0 hb'.aestronglyMeasurable
  have hcI := integral_eq_lintegral_of_nonneg_ae hc0 hc.aestronglyMeasurable
  have hreal : (∫ w, b w ∂P) = (∫ w, a w ∂P) * (∫ w, c w ∂P) := by
    rw [haI,hbI,hcI,← ENNReal.toReal_mul]
    congr 1
    simpa only [a,b,c,apply_ite,ENNReal.ofReal_zero] using hregen
  have hepos : ∀ᵐ w ∂P, 0 < e w := by
    have hh := hLaw 0
    simp at hh
    rw [ae_iff]
    rw [show {w | ¬ 0 < e w} = {w | 0 < e w}ᶜ from rfl, measure_compl (measurableSet_lt measurable_const he) (measure_ne_top _ _), measure_univ, hh, tsub_self]
  have hpos := (randomPositiveTimeMaximumMeasurable P X hX e he hepos).2 beta hb
  change (∫ w,a w ∂P) = (∫ w,b w ∂P) / (∫ w,c w ∂P)
  exact (eq_div_iff (ne_of_gt hpos)).mpr hreal.symm
