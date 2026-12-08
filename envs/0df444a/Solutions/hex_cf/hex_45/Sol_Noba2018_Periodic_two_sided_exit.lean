-- Prove2me | solution 1 for Noba2018.Periodic.two_sided_exit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T17:47:36.355068+00:00
-- url     : https://prove2.me/submissions/4d71a98b-2193-4b6a-bc35-03d5858c3d87

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
import Theorems.hex_3e.hex_c7.Thm_LoeffenRenaud2010_Bridges_positive_exponent_not_antitone
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section

private theorem coe_iInf_crossing {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (w : Ω) (p : ℝ → Prop) (h0 : ¬ p (X 0 w)) :
    (⨅ (t : ℝ≥0) (_ : p (X t w)), (t : ℝ≥0∞)) =
      sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ p (X u w)} := by
  apply le_antisymm
  · apply le_sInf
    rintro z ⟨t,ht,rfl,hp⟩
    exact (iInf_le _ t).trans (iInf_le _ hp)
  · apply le_iInf
    intro t
    apply le_iInf
    intro hp
    apply sInf_le
    exact ⟨t,lt_of_le_of_ne (by simp) (Ne.symm (by rintro rfl; exact h0 hp)),rfl,hp⟩

private theorem expExitIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (q : ℝ) (hq : 0 ≤ q) (U D : Ω → ℝ≥0∞)
    (hU : Measurable U) (hD : Measurable D) :
    (∫⁻ w, if U w < D w then ENNReal.ofReal (Real.exp (-(q * (U w).toReal))) else 0 ∂P) =
      ENNReal.ofReal (∫ w, if U w < D w then discountedAt q (U w) else 0 ∂P) := by
  let f (w : Ω) : ℝ := if U w < D w then Real.exp (-(q * (U w).toReal)) else 0
  have hm : Measurable f := by
    exact Measurable.ite (measurableSet_lt hU hD)
      ((measurable_const.mul (hU.ennreal_toReal)).neg.exp) measurable_const
  have hn (w : Ω) : 0 ≤ f w := by dsimp [f]; split <;> positivity
  have hB (w : Ω) : ‖f w‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn w)]
    dsimp [f]
    split
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq ENNReal.toReal_nonneg))
    · norm_num
  have hi : Integrable f P := (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall hB)
  have he (w : Ω) : (if U w < D w then discountedAt q (U w) else 0) = f w := by
    by_cases h : U w < D w
    · simp only [f,h,if_true]
      cases hu : U w using ENNReal.recTopCoe with
      | top => exact (not_lt_of_ge le_top (hu ▸ h)).elim
      | coe t => simp [discountedAt, neg_mul]
    · simp [f,h]
  simp_rw [he]
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  congr 1
  funext w
  dsimp [f]
  split <;> simp_all

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V) :
    ∀ a > 0, ∀ x ∈ Icc (0 : ℝ) a,
      twoSidedExitExpectationCorrected L q a x = ENNReal.ofReal (W x/W a) ∧
      downExitValue L q a x = ENNReal.ofReal (Z q W x-Z q W a*W x/W a) := by
  classical
  have H : ∃ t : ℝ, 0 ≤ t ∧ ∀ θ : ℝ, t ≤ θ → q < L.ψ θ := by
    by_cases h : L.BoundedVariation
    · have hd : 0 < L.drift := lt_of_not_ge (fun hl => hL.1 ⟨h,Or.inl hl⟩)
      exact p2m81_bv_driftpos_eventual_psi_above_no_standing_public L q hq hd h
    · exact chat04_psi_eventually_gt_of_unbounded_variation L q hq h
  obtain ⟨t,ht,hT⟩ := H
  obtain ⟨S,mS,κ,hκ,F,Y,hpath,hc,hσ,hν⟩ := LoeffenRenaud2010.Bridges.canonical_real_path_law L
  letI : MeasurableSpace S := mS
  let Q : Measure S := P.map κ
  letI : IsProbabilityMeasure Q := Y.isProbability
  have hψ (r : ℝ) : L.ψ r = Y.ψ r := by
    unfold SpectrallyNegativeLevy.ψ
    rw [hc,hσ,hν]
  have hNA := LoeffenRenaud2010.Bridges.positive_exponent_not_antitone Y t ht
    (by rw [← hψ]; exact hq.trans (hT t le_rfl))
  have hYm (u : ℝ≥0) : Measurable (Y.X u) := (Y.adapted u).mono (F.le u) le_rfl
  have hJ : Measurable (fun z : ℝ≥0 × S => Y.X z.1 z.2) :=
    rightContinuous_measurable_sections_joint_evaluation Y.X hYm (fun w u => Y.rightCont w u)
  have hLev := Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process Q F Y
  obtain ⟨D,hDY,hD⟩ :=
    Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram
      Q F Y hLev hJ hNA L.ψ (fun r _ => hψ r)
  obtain ⟨ψ,U,hLap,hU,_,_,_,hEx⟩ := source_result8_1_v2 S Q D
  have hIdent (s : ℝ) (hs : 0 ≤ s) : L.ψ s = ψ s :=
    ((hD s 1 hs (by norm_num)).2).trans ((hLap s 1 hs (by norm_num)).2).symm
  have hUq := hU q hq.le
  let b := max t (Phi ψ q)
  have hn : ∀ s > b, 0 ≤ s := fun s hs => ht.trans ((le_max_left t _).trans hs.le)
  have hP : ∀ s > b, q < L.ψ s := fun s hs => hT s ((le_max_left t _).trans hs.le)
  have hWp : ∀ y > 0, U q y = W y := by
    apply continuousOn_Ioi_eq_of_laplace_eq (U q) W b
      (hUq.2.2.2.1.mono Ioi_subset_Ici_self) (hW.2.2.1.mono Ioi_subset_Ici_self)
      (fun y _ => hUq.2.2.1 y) (fun y hy => hW.2.1 y hy.le)
    intro s hs
    have H₁ := hUq.2.2.2.2.2 s (hn s hs) (lt_of_le_of_lt (le_max_right t _) hs)
    have H₂ := hW.2.2.2.2 s (hn s hs) (hP s hs)
    change IntegrableOn (fun y : ℝ => Real.exp (-(s*y))*W y) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ), Real.exp (-(s*y))*W y) = (L.ψ s-q)⁻¹ at H₂
    have H₂' : IntegrableOn (fun y : ℝ => Real.exp (-s*y)*W y) (Ioi 0) ∧
        (∫ y in Ioi (0:ℝ), Real.exp (-s*y)*W y) = (L.ψ s-q)⁻¹ := by
      simpa only [neg_mul] using H₂
    exact ⟨H₁.1,H₂'.1,H₁.2.trans ((congrArg (fun z => (z-q)⁻¹)
      (hIdent s (hn s hs)).symm).trans H₂'.2.symm)⟩
  have hWE : U q = W := by
    funext y
    rcases lt_trichotomy y 0 with hy|rfl|hy
    · rw [hUq.2.1 y hy,hW.1 y hy]
    · have h₁ := (hUq.2.2.2.1 0 (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr (le_refl 0))).mono Ioi_subset_Ici_self
      have h₂ := (hW.2.2.1 0 (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr (le_refl 0))).mono Ioi_subset_Ici_self
      have hi : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), y ∈ Ioi 0 := self_mem_nhdsWithin
      have hEq : U q =ᶠ[𝓝[>] (0:ℝ)] W := hi.mono (fun y hy => hWp y hy)
      exact tendsto_nhds_unique h₁ (h₂.congr' hEq.symm)
    · exact hWp y hy
  intro a ha x hx
  obtain ⟨_,hUp,hDown⟩ := hEx q x a hq.le ha hx.2
  rw [hWE,hDY] at hUp hDown
  let up : S → ℝ≥0∞ := tauPlus (shifted Y.X x) a
  let dn : S → ℝ≥0∞ := tauMinus (shifted Y.X x) 0
  have hM (u : ℝ≥0) : Measurable (shifted Y.X x u) := measurable_const.add (hYm u)
  have hR (w : S) (u : ℝ≥0) : ContinuousWithinAt (fun s => shifted Y.X x s w) (Ici u) u :=
    continuousWithinAt_const.add (Y.rightCont w u)
  have hu : Measurable (fun w => (up w : ℝ≥0∞)) :=
    (strict_passage_extended_clocks_measurable _ a hM hR).1
  have hd : Measurable (fun w => (dn w : ℝ≥0∞)) :=
    (strict_passage_extended_clocks_measurable _ 0 hM hR).2
  have hUclock (w : Ω) : twoSidedExitUpTimeCorrected L (a-x) w = (up (κ w) : ℝ≥0∞) := by
    unfold twoSidedExitUpTimeCorrected up tauPlus
    rw [coe_iInf_crossing _ _ _ (by simpa [L.X_zero] using not_lt_of_ge (sub_nonneg.mpr hx.2))]
    congr 1
    ext z
    simp only [mem_setOf_eq,shifted,hpath]
    constructor <;> rintro ⟨u,hu,rfl,hz⟩ <;> exact ⟨u,hu,rfl,by linarith⟩
  have hDclock (w : Ω) : twoSidedExitDownTimeCorrected L (-x) w = (dn (κ w) : ℝ≥0∞) := by
    unfold twoSidedExitDownTimeCorrected dn tauMinus
    rw [coe_iInf_crossing L.X w (fun z : ℝ => z < -x)
      (by change ¬ L.X 0 w < -x; rw [L.X_zero]; exact not_lt_of_ge (neg_nonpos.mpr hx.1))]
    congr 1
    ext z
    simp only [mem_setOf_eq,shifted,hpath]
    constructor <;> rintro ⟨u,hu,rfl,hz⟩ <;> exact ⟨u,hu,rfl,by linarith⟩
  have payM (U D : S → ℝ≥0∞) (hU : Measurable U) (hD : Measurable D) :
      Measurable (fun w => if U w < D w then ENNReal.ofReal (Real.exp (-(q*(U w).toReal))) else 0) :=
    Measurable.ite (measurableSet_lt hU hD) (((measurable_const.mul hU.ennreal_toReal).neg.exp).ennreal_ofReal)
      measurable_const
  have tUp := lintegral_map (μ := P) (payM up dn hu hd) hκ
  have tDn := lintegral_map (μ := P) (payM dn up hd hu) hκ
  constructor
  · unfold twoSidedExitExpectationCorrected
    simp only [hUclock,hDclock]
    exact tUp.symm.trans ((expExitIntegral Q q hq.le up dn hu hd).trans
      (congrArg ENNReal.ofReal hUp))
  · unfold downExitValue
    simp only [hUclock,hDclock,neg_mul]
    exact tDn.symm.trans ((expExitIntegral Q q hq.le dn up hd hu).trans
      (congrArg ENNReal.ofReal hDown))
