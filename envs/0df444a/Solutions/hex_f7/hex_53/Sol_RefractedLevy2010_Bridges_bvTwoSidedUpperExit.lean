-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvTwoSidedUpperExit
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:59:11.788572+00:00
-- url     : https://prove2.me/submissions/4bec144f-c00e-460c-a20f-ebfd47f8cfdd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_c4.hex_7c.Thm_RefractedLevy2010_Bridges_bvScaleOriginExact
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_72.hex_d1.Thm_RefractedLevy2010_Bridges_bvRefractionExistence
import Theorems.hex_26.hex_09.Thm_RefractedLevy2010_Bridges_bvUpperExitBelowThreshold
import Theorems.hex_6d.hex_5d.Thm_RefractedLevy2010_Bridges_bvUpperExitAboveThreshold
import Theorems.hex_99.hex_e2.Thm_RefractedLevy2010_Bridges_bvUpperExitAlgebra
import Theorems.hex_b9.hex_bd.Thm_RefractedLevy2010_Bridges_refractedBVUpperPayoffFamily
import Theorems.hex_d4.hex_a7.Thm_RefractedLevy2010_Bridges_inclusiveEntranceClock
import Theorems.hex_e8.hex_a7.Thm_RefractedLevy2010_Bridges_classicalUpperExitExact
import Theorems.hex_a7.hex_18.Thm_RefractedLevy2010_Bridges_upperAtRefractionThreshold
import Theorems.hex_0d.hex_92.Thm_RefractedLevy2010_Bridges_lowerBeforeRefractionThreshold
import Theorems.hex_bf.hex_43.Thm_RefractedLevy2010_Bridges_distinctPassageNoFiniteTie

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 850000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ b x 0 / w W V δ b a 0 := by
  have hVn (v : ℝ) : 0 ≤ V v := by
    by_cases hv : 0 ≤ v
    · exact hV.2.1 v hv
    · rw [hV.1 v (lt_of_not_ge hv)]
  have hWn (v : ℝ) : 0 ≤ W v := by
    by_cases hv : 0 ≤ v
    · exact hW.2.1 v hv
    · rw [hW.1 v (lt_of_not_ge hv)]
  have hWmon : Monotone W := by
    intro i j hij
    by_cases hj : j < 0
    · rw [hW.1 i (hij.trans_lt hj),hW.1 j hj]
    by_cases hi : i < 0
    · rw [hW.1 i hi]; exact hWn j
    exact hW.2.2.2.1 (mem_Ici.mpr (le_of_not_gt hi)) (mem_Ici.mpr (le_of_not_gt hj)) hij
  have hd := hδ.1.trans (hδ.2 hBV)
  have hW0 : 0 < W 0 := by
    rw [Bridges.bvScaleOriginExact X q hq hBV hd W hW]; positivity
  have hWb : 0 < W b := hW0.trans_le (hWmon hb)
  have hWbelow (v : ℝ) (hvb : v ≤ b) : w W V δ b v 0 = W v := by
    unfold w
    rw [sub_zero,intervalIntegral.integral_of_ge hvb]
    have hzero : (∫ z in Ioc v b, V (v-z)*deriv W (z-0)) = 0 := by
      calc
        _ = ∫ z in Ioc v b, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ioc (by
          intro z hz
          change V (v-z)*deriv W (z-0) = 0
          rw [hV.1 _ (sub_neg.mpr hz.1),zero_mul])
        _ = 0 := by simp
    rw [hzero,neg_zero,mul_zero,add_zero]
  by_cases hba' : b < a
  · obtain ⟨p,hpm,hp,hRestart⟩ := Bridges.refractedBVUpperPayoffFamily X δ b q a hδ hBV hq
    obtain ⟨Y,_,hσ,hν,hψ,hdY⟩ := Bridges.subtractDeterministicDrift X δ
    have hYbv : Y.BoundedVariation := by
      simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using hBV
    have hYd : 0 < Y.drift := by rw [hdY]; exact sub_pos.mpr (hδ.2 hBV)
    have hVY : IsScaleFunction Y q V := by
      refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
      intro θ hθ H
      simpa only [hψ,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hψ] using H)
    have hV0 : 0 < V 0 := by
      rw [Bridges.bvScaleOriginExact Y q hq hYbv hYd V hVY]; positivity
    have hVa : 0 < V (a-b) := hV0.trans_le
      (hV.2.2.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (sub_nonneg.mpr hba))
        (sub_nonneg.mpr hba))
    have hWa : 0 < w W V δ b a 0 := by
      unfold w
      simp only [sub_zero]
      have hi : 0 ≤ ∫ z in b..a, V (a-z)*deriv W z :=
        intervalIntegral.integral_nonneg hba (fun z _ => mul_nonneg (hVn _) hWmon.deriv_nonneg)
      exact (hW0.trans_le (hWmon ha.le)).trans_le (le_add_of_nonneg_right (mul_nonneg hδ.1.le hi))
    have hBelow (y : ℝ) (hyb : y ≤ b) : p y = W y/W b*p b := by
      by_cases hy : 0 ≤ y
      · by_cases hb' : 0 < b
        · obtain ⟨Uy,hUy,_⟩ := Bridges.bvRefractionExistence X hcomplete δ b y hδ hBV
          rw [hp y Uy hUy]
          exact Bridges.bvUpperExitBelowThreshold X δ b q a y hδ hBV hq hb' hba hy hyb
            W hW Uy hUy p (hRestart y Uy hUy)
        · have he : y = b := le_antisymm hyb ((le_of_not_gt hb').trans hy)
          rw [he,div_self hWb.ne',one_mul]
      · obtain ⟨Uy,hUy,_⟩ := Bridges.bvRefractionExistence X hcomplete δ b y hδ hBV
        rw [hW.1 y (lt_of_not_ge hy),zero_div,zero_mul,hp y Uy hUy,exitValue]
        apply integral_eq_zero_of_ae
        filter_upwards [hUy.2.2] with ω hω
        have h0 : Uy 0 ω = y := by simpa [X.X_zero] using hω 0
        have hclock : lower Uy 0 ω = 0 := by
          have hh : Uy 0 ω ∈ Iio (0 : ℝ) := h0 ▸ lt_of_not_ge hy
          unfold lower
          rw [show (⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ Uy t ω < 0), (t : ℝ≥0∞)) =
              (⨅ t : ℝ≥0, ⨅ (_ : Uy t ω ∈ Iio (0 : ℝ)), (t : ℝ≥0∞)) from
            Bridges.inclusiveEntranceClock (fun t => Uy t ω) (Iio 0) isOpen_Iio (hUy.2.1.2.1 ω 0)]
          apply le_antisymm _ bot_le
          exact (iInf_le _ (0 : ℝ≥0)).trans (iInf_le _ hh)
        have hfalse : ¬ (ω ∈ {ω | upper Uy a ω < lower Uy 0 ω} ∧ upper Uy a ω < ⊤) := by
          intro h
          have hlt : upper Uy a ω < lower Uy 0 ω := h.1
          rw [hclock] at hlt
          exact not_lt_zero hlt
        exact if_neg hfalse
    have hAbove (y : ℝ) (hy : b ≤ y) (hya : y ≤ a) :
        p y = V (y-b)/V (a-b)+(p b/W b)*(w W V δ b y 0 - V (y-b)/V (a-b)*w W V δ b a 0) := by
      obtain ⟨Uy,hUy,_⟩ := Bridges.bvRefractionExistence X hcomplete δ b y hδ hBV
      rw [hp y Uy hUy]
      exact Bridges.bvUpperExitAboveThreshold X hcomplete
        δ b q a y hδ hBV hq hb hba' hy hya W V hW hV Uy hUy p hBelow (hRestart y Uy hUy)
    rw [← hp x U hU]
    exact Bridges.bvUpperExitAlgebra p V W (fun y => w W V δ b y 0) b a hba hWb
      hV0 hVa hWa (fun y _ hy => ⟨hBelow y hy,hWbelow y hy⟩) hAbove (hWbelow b le_rfl) x hx hxa
  · have he : a = b := le_antisymm (le_of_not_gt hba') hba
    subst a
    rw [hWbelow x hxa,hWbelow b le_rfl]
    have H := Bridges.classicalUpperExitExact X (fun h => hd.not_ge h.2) q hq W hW b ha x hxa
    rw [← H]
    unfold exitValue
    apply integral_congr_ae
    let Y := baseProcess X x
    filter_upwards [hU.2.2,Bridges.upperAtRefractionThreshold X δ b x hδ.1.le U hU,
      Bridges.lowerBeforeRefractionThreshold X δ b x 0 hδ.1.le U hU] with ω hω hT hL
    change upper U b ω = upper Y b ω at hT
    change (lower U 0 ω < upper U b ω ↔ lower Y 0 ω < upper Y b ω) at hL
    have h0 : U 0 ω = x := by simpa [X.X_zero] using hω 0
    have hY0 : Y 0 ω = x := by simp [Y,baseProcess,X.X_zero]
    have hTie : lower U 0 ω = upper U b ω → upper U b ω = ⊤ :=
      Bridges.distinctPassageNoFiniteTie U ω (hU.2.1.2.1 ω) b 0 (h0 ▸ hx) (h0 ▸ hxa) ha
    have hYTie : lower Y 0 ω = upper Y b ω → upper Y b ω = ⊤ :=
      Bridges.distinctPassageNoFiniteTie Y ω (fun t => continuousWithinAt_const.add (X.rightCont ω t))
        b 0 (hY0 ▸ hx) (hY0 ▸ hxa) ha
    have hEq : upper U b ω < lower U 0 ω ↔ upper Y b ω < lower Y 0 ω := by
      constructor
      · intro h
        rcases lt_trichotomy (upper Y b ω) (lower Y 0 ω) with hu|hu|hu
        · exact hu
        · exact False.elim ((h.trans_le le_top).ne (hT.trans (hYTie hu.symm)))
        · exact False.elim (h.not_ge (hL.mpr hu).le)
      · intro h
        rcases lt_trichotomy (upper U b ω) (lower U 0 ω) with hu|hu|hu
        · exact hu
        · exact False.elim ((h.trans_le le_top).ne (hT.symm.trans (hTie hu.symm)))
        · exact False.elim (h.not_ge (hL.mp hu).le)
    split_ifs with H K K
    · exact congrArg (fun t : ℝ≥0∞ => Real.exp (-q*t.toReal)) hT
    · have h := hEq.mp H.1
      exact False.elim (K ⟨h,h.trans_le le_top⟩)
    · have h := hEq.mpr K.1
      exact False.elim (H ⟨h,h.trans_le le_top⟩)
    · rfl
