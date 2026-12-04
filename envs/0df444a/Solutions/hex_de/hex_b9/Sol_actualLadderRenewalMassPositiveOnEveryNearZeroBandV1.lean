-- Prove2me | solution 1 for actualLadderRenewalMassPositiveOnEveryNearZeroBandV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:58:12.031398+00:00
-- url     : https://prove2.me/submissions/1c85b64f-8d70-4ab2-a28d-a5deda7985b8

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (W : Measure ℝ) (u : ℝ)
    (hX : IsRealLevyProcess P X)
    (hLaplace : ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0 : ℝ)
        else Real.exp (-runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*u))
    (hW : ∀ B : Set ℝ, MeasurableSet B → W B =
      ∫⁻ r : ℝ in Ici 0, P {w | let tau := inverseLocalTime L r.toNNReal w
        tau ≠ ⊤ ∧ runningMaximum X (tau.untopD 0) w ∈ B} ∂volume) :
    ∀ x : ℝ, 0 < x → 0 < W (Icc 0 x) := by
  classical
  intro x hx
  have hMax : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w hz hw t
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun s => X s w) (fun s => (hw s).1) (fun s => by
        rcases (hw s).2 with h | h
        · subst s; exact ⟨X 0 w,by simp⟩
        · exact h) t
    have hBound : BddAbove ((fun s => X s w) '' Icc 0 t) :=
      ⟨b,fun y ⟨s,hs,hy⟩ => hy ▸ hb ⟨⟨s,hs⟩,rfl⟩⟩
    rw [← hz]
    exact le_csSup hBound ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  let H (t : NNReal) (w : Ω) := runningMaximum X ((inverseLocalTime L t w).untopD 0) w
  let A (t : NNReal) : Set Ω := {w | inverseLocalTime L t w ≠ ⊤ ∧ H t w ∈ Icc 0 x}
  let f (t : NNReal) (w : Ω) := if inverseLocalTime L t w = ⊤ then (0:ℝ) else Real.exp (-H t w)
  let c : ℝ := Real.exp (-x)
  let k : ℝ := (1-c)/2
  have hc : c < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hk : 0 < k := by dsimp [k]; linarith
  have hEst (t : NNReal) : Real.exp (-(t:ℝ)*u) ≤ c + (P (A t)).toReal := by
    let B := toMeasurable P (A t)
    have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
    have hSub : A t ⊆ B := subset_toMeasurable _ _
    have hMB : P B = P (A t) := measure_toMeasurable (μ := P) (A t)
    have hfint : Integrable (f t) P := by
      by_contra hn
      have hEq := hLaplace t
      change (∫ w, f t w ∂P) = _ at hEq
      rw [integral_undef hn] at hEq
      exact (Real.exp_ne_zero _) hEq.symm
    have hBi : Integrable (B.indicator (fun _ => (1:ℝ))) P :=
      (integrable_const _).indicator hBm
    have hPoint : ∀ᵐ w ∂P, f t w ≤ c + B.indicator (fun _ => (1:ℝ)) w := by
      filter_upwards [hMax] with w hMw
      have hz : 0 ≤ H t w := hMw _
      by_cases hB : w ∈ B
      · rw [indicator_of_mem hB]
        have hf : f t w ≤ 1 := by
          dsimp [f]
          split_ifs
          · exact zero_le_one
          · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
        linarith
      · rw [indicator_of_notMem hB,add_zero]
        by_cases hT : inverseLocalTime L t w = ⊤
        · simpa [f,hT] using hc0
        · have hxH : x < H t w := by
            by_contra! h
            exact hB (hSub ⟨hT,hz,h⟩)
          simpa only [f,if_neg hT,c] using Real.exp_le_exp.mpr (neg_le_neg hxH.le)
    have hh := integral_mono_ae hfint ((integrable_const _).add hBi) hPoint
    have hEq := hLaplace t
    change (∫ w, f t w ∂P) = _ at hEq
    rw [hEq] at hh
    change Real.exp (-(t:ℝ)*u) ≤ ∫ w, c + B.indicator (fun _ => (1:ℝ)) w ∂P at hh
    rw [integral_add (integrable_const c) hBi,integral_indicator hBm] at hh
    simpa [integral_const,Measure.real,hMB] using hh
  have hCnt : Continuous (fun r : ℝ => Real.exp (-r*u)) :=
    Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
  have hOne : c+k < Real.exp (-(0:ℝ)*u) := by simp; dsimp [k]; linarith
  have hEv : ∀ᶠ r : ℝ in 𝓝 0, c+k < Real.exp (-r*u) :=
    hCnt.continuousAt.tendsto (Ioi_mem_nhds hOne)
  obtain ⟨e,he,hNear⟩ := Metric.eventually_nhds_iff.mp hEv
  let J : Set ℝ := Ioo 0 e
  have hJ : MeasurableSet J := measurableSet_Ioo
  have hBound (r : ℝ) (hr : r ∈ J) : ENNReal.ofReal k ≤ P (A r.toNNReal) := by
    have hr' : dist r (0:ℝ) < e := by
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hr.1.le] using hr.2
    have hSmall : c+k < Real.exp (-r*u) := hNear hr'
    have hLarge := hEst r.toNNReal
    rw [Real.coe_toNNReal r hr.1.le] at hLarge
    have hReal : k ≤ (P (A r.toNNReal)).toReal := by linarith
    simpa only [ENNReal.ofReal_toReal (measure_ne_top P _)] using ENNReal.ofReal_le_ofReal hReal
  have hVol : ((volume : Measure ℝ).restrict (Ici 0)) J = ENNReal.ofReal e := by
    rw [Measure.restrict_apply hJ,inter_eq_left.mpr (show J ⊆ Ici 0 from fun _ hr => hr.1.le)]
    change volume (Ioo 0 e) = _
    rw [Real.volume_Ioo,sub_zero]
  rw [hW _ measurableSet_Icc]
  change 0 < ∫⁻ r : ℝ in Ici 0, P (A r.toNNReal) ∂volume
  calc
    0 < ENNReal.ofReal k * ((volume : Measure ℝ).restrict (Ici 0)) J := by
      rw [hVol]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hk).ne' (ENNReal.ofReal_pos.mpr he).ne'
    _ = ∫⁻ r : ℝ in Ici 0, J.indicator (fun _ => ENNReal.ofReal k) r ∂volume := by
      rw [lintegral_indicator hJ,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ∫⁻ r : ℝ in Ici 0, P (A r.toNNReal) ∂volume := by
      apply lintegral_mono
      intro r
      by_cases hr : r ∈ J
      · rw [indicator_of_mem hr]
        exact hBound r hr
      · rw [indicator_of_notMem hr]
        exact zero_le
