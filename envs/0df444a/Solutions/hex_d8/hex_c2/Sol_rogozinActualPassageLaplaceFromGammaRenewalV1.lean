-- Prove2me | solution 1 for rogozinActualPassageLaplaceFromGammaRenewalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:24:36.501576+00:00
-- url     : https://prove2.me/submissions/2a2a79c0-7d3a-43d7-a09e-6043d6cd691a

import Theorems.hex_e1.hex_74.Thm_actualLadderWeightedStrictUpperEntranceAtZeroRateV1
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
open MeasureTheory Set Filter Kyprianou.Ch07 Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private lemma rbInfStrictValue (f : NNReal → ℝ) (b : ℝ)
    (hr : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t)
    (hT : sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | 0 < t ∧ b < f t}) ≠ ⊤) :
    b ≤ f ((sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ b < f t})).untopD 0) := by
  let S : Set (WithTop NNReal) :=
    (fun u : NNReal => (u : WithTop NNReal)) '' {u : NNReal | 0 < u ∧ b < f u}
  let T := sInf S
  change T ≠ ⊤ at hT
  change b ≤ f (T.untopD 0)
  let t := T.untopD 0
  have htt : (t : WithTop NNReal) = T := by
    cases h : T
    · exact (hT h).elim
    · change ((T.untopD 0 : NNReal) : WithTop NNReal) = _
      rw [h, WithTop.untopD, WithTop.recTopCoe_coe]; rfl
  by_contra! hbad
  have hev : ∀ᶠ u in 𝓝[Ici t] t, f u < b :=
    (hr t).eventually (gt_mem_nhds hbad)
  obtain ⟨e,he,hev''⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let a : NNReal := t + ⟨e/2,by positivity⟩
  have hta : t < a := by
    change (t:ℝ) < (t:ℝ)+e/2
    linarith
  have hlt : T < (a : WithTop NNReal) := htt ▸ WithTop.coe_lt_coe.mpr hta
  have hw : ∃ u ∈ S, u < (a : WithTop NNReal) := by
    by_contra! hno
    exact (not_le_of_gt hlt) (le_sInf hno)
  obtain ⟨u',⟨u,hu,rfl⟩,hau⟩ := hw
  have htu : t ≤ u := by
    apply WithTop.coe_le_coe.mp
    rw [htt]
    exact sInf_le (Set.mem_image_of_mem _ hu)
  have huA : u < a := WithTop.coe_lt_coe.mp hau
  have hball : u ∈ Metric.ball t e := by
    change dist (u:ℝ) (t:ℝ) < e
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htu))]
    have he' : (u:ℝ) < (t:ℝ)+e/2 := by exact_mod_cast huA
    linarith
  exact (not_lt_of_ge (hev'' ⟨hball,htu⟩).le) hu.2


theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hNonSub : ¬ IsSubordinatorProcess P X)
    (φ : ℝ → ℝ)
    (hTime : ∀ t : NNReal, ∀ b : ℝ, 0 ≤ b →
      (∫ w, let u := inverseLocalTime L t w
        if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*φ b))
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume)
    (a C p : ℝ) (ha : 0 < a) (hC : 0 < C) (hp : 0 < p)
    (hφ : ∀ b : ℝ, 0 < b → φ b = C*b^p)
    (hUDensity : ∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ y : ℝ in B ∩ Ioi 0, ENNReal.ofReal (C⁻¹ * y^(p-1) / Real.Gamma p))
    (hY : Measurable (fun w => X ((firstEntranceTime X 0 (Ioi a) w).untopD 0) w)) :
    let T := firstEntranceTime X 0 (Ioi a)
    let Y := fun w => X ((T w).untopD 0) w
    let ν := (P.restrict {w | T w ≠ ⊤}).map Y
    (∀ b : ℝ, 0 < b → (∫⁻ y, ENNReal.ofReal (Real.exp (-b*y)) ∂ν) < ⊤) ∧
    (∀ b : ℝ, 0 < b → (∫⁻ y, ENNReal.ofReal (Real.exp (-b*y)) ∂ν) =
      ENNReal.ofReal (b^p / Real.Gamma p) *
      (∫⁻ y in Ioi a, ENNReal.ofReal (y^(p-1)*Real.exp (-b*y)))) := by
  let T := firstEntranceTime X 0 (Ioi a)
  let Y := fun w => X ((T w).untopD 0) w
  let D := {w | T w ≠ ⊤}
  let ν := (P.restrict D).map Y
  have hT : AEMeasurable T P := Kyprianou.Ch06.strictUpperEntranceAEMeasurable P X hX a
  let D' := {w | hT.mk T w ≠ ⊤}
  have hDm : MeasurableSet D' := (hT.measurable_mk (measurableSet_singleton ⊤)).compl
  have hDe : D =ᵐ[P] D' := by
    filter_upwards [hT.ae_eq_mk] with w hw
    change (T w ≠ ⊤) = (hT.mk T w ≠ ⊤)
    rw [hw]
  have hYLower : ∀ᵐ w ∂P.restrict D', a ≤ Y w := by
    rw [ae_restrict_iff' hDm]
    filter_upwards [hX.2.2.2.2,hDe] with w hw hd hwd
    have hfin : T w ≠ ⊤ := by
      change (T w ≠ ⊤) = (hT.mk T w ≠ ⊤) at hd
      rw [hd]
      exact hwd
    have hS : sInf ((fun t : NNReal => (t:WithTop NNReal)) '' {t : NNReal | 0 < t ∧ a < X t w}) = T w := by
      unfold T firstEntranceTime
      simp only [mem_Ioi,zero_add]
    change a ≤ X ((T w).untopD 0) w
    have hF := rbInfStrictValue (fun t => X t w) a (fun t => (hw t).1) (by rw [hS]; exact hfin)
    rw [hS] at hF
    exact hF
  let g (b y : ℝ) := Real.exp (-b*y)
  have hgm (b : ℝ) : Measurable (g b) := by unfold g; fun_prop
  have hgi (b : ℝ) (hb : 0 < b) : Integrable (fun w => g b (Y w)) (P.restrict D') := by
    apply (integrable_const (1:ℝ)).mono' ((hgm b).comp hY).aestronglyMeasurable
    filter_upwards [hYLower] with w hw
    change ‖Real.exp (-b*Y w)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (ha.le.trans hw))
  have hLin (b : ℝ) (hb : 0 < b) :
      (∫⁻ y, ENNReal.ofReal (g b y) ∂ν) =
        ENNReal.ofReal (∫ w, g b (Y w) ∂P.restrict D') := by
    unfold ν
    rw [lintegral_map (hgm b).ennreal_ofReal hY,Measure.restrict_congr_set hDe,
      ofReal_integral_eq_lintegral_ofReal (hgi b hb)
        (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
  refine ⟨fun b hb => (hLin b hb).trans_lt ENNReal.ofReal_lt_top,?_⟩
  intro b hb
  have hPosφ : 0 < φ b := by rw [hφ b hb]; positivity
  have hWeighted := actualLadderWeightedStrictUpperEntranceAtZeroRateV1 P X F L hX hL hNonSub
    φ hTime U hU b a hb.le hPosφ
  have hWeq :
      (∫ w, g b (Y w) ∂P.restrict D') =
        ∫ w, let τ := T w; if τ = ⊤ then 0 else g b (Y w) ∂P := by
    rw [← integral_indicator hDm]
    apply integral_congr_ae
    filter_upwards [hDe] with w hw
    change (T w ≠ ⊤) = (w ∈ D') at hw
    by_cases ht : T w = ⊤
    · have h' : w ∉ D' := by rw [← hw]; simp [ht]
      rw [indicator_of_notMem h']
      simp [ht]
    · have h' : w ∈ D' := by rw [← hw]; exact ht
      rw [indicator_of_mem h']
      simp [ht]
  have hgN (y : ℝ) : 0 ≤ g b y := Real.exp_nonneg _
  have hUeq : U = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun y : ℝ => ENNReal.ofReal (C⁻¹*y^(p-1)/Real.Gamma p)) := by
    ext B hB
    rw [hUDensity B hB, withDensity_apply _ hB, Measure.restrict_restrict hB]
  have hURest : U.restrict (Ioi a) = (volume.restrict (Ioi a)).withDensity
      (fun y : ℝ => ENNReal.ofReal (C⁻¹*y^(p-1)/Real.Gamma p)) := by
    rw [hUeq,restrict_withDensity measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi ha.le)]
  rw [hLin b hb,hWeq]
  change ENNReal.ofReal (∫ w, let τ := firstEntranceTime X 0 (Ioi a) w
    if τ = ⊤ then 0 else Real.exp (-b*X (τ.untopD 0) w) ∂P) = _
  rw [hWeighted, hφ b hb, ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hb.le _))]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hgN) (hgm b).aestronglyMeasurable]
  have hFiniteL :
      (∫⁻ y in Ioi a, ENNReal.ofReal (g b y) ∂U) ≠ ⊤ := by
    rw [hURest,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hgm b).ennreal_ofReal]
    have hInt := Real.integral_rpow_mul_exp_neg_mul_Ioi hp hb
    have hf : IntegrableOn (fun y : ℝ => y^(p-1)*Real.exp (-(b*y))) (Ioi 0) := by
      by_contra hh
      rw [integral_undef hh] at hInt
      have hPos : 0 < (1/b)^p * Real.Gamma p :=
        mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hb) _) (Real.Gamma_pos_of_pos hp)
      linarith
    have hf' := (hf.mono_set (Ioi_subset_Ioi ha.le)).const_mul (C⁻¹ / Real.Gamma p)
    have hfNonneg : ∀ᵐ y ∂volume.restrict (Ioi a), 0 ≤ (C⁻¹/Real.Gamma p)*(y^(p-1)*Real.exp (-(b*y))) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
      exact mul_nonneg (div_nonneg (inv_nonneg.mpr hC.le) (Real.Gamma_pos_of_pos hp).le)
        (mul_nonneg (Real.rpow_nonneg (ha.trans hy).le _) (Real.exp_nonneg _))
    have hFin := (hasFiniteIntegral_iff_ofReal hfNonneg).mp hf'.2
    apply ne_top_of_lt
    refine lt_of_eq_of_lt ?_ hFin
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul' (Real.exp_nonneg _),g,neg_mul]
    congr 1
    ring
  rw [ENNReal.ofReal_toReal hFiniteL, hURest,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hgm b).ennreal_ofReal,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul' (Real.exp_nonneg _)]
  have hpow : 0 ≤ b^p := Real.rpow_nonneg hb.le _
  rw [← ENNReal.ofReal_mul (mul_nonneg hC.le hpow),
      ← ENNReal.ofReal_mul (div_nonneg hpow (Real.Gamma_pos_of_pos hp).le)]
  congr 1
  field_simp [hC.ne', (Real.Gamma_pos_of_pos hp).ne']
