-- Prove2me | solution 1 for Mata2024.Bridges.exitOccupationSlopeContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:54:06.491584+00:00
-- url     : https://prove2.me/submissions/d508ee15-dca0-4b67-bd17-2cf23e35ce57

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_7f.hex_1c.Thm_Mata2024_Bridges_baseLevyJointVersionAtExpClock
import Theorems.hex_bb.hex_3b.Thm_Mata2024_Bridges_baseLevyInteriorPassageContinuity
import Theorems.hex_42.hex_ca.Thm_Mata2024_Bridges_exponentialClockAvoidsRandomTime
import Theorems.hex_f2.hex_18.Thm_Mata2024_Bridges_shiftedFirstPassagesMeasurable
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Theorems.hex_01.hex_21.Thm_Mata2024_Bridges_drawdownCountableAvoidance
import Theorems.hex_eb.hex_37.Thm_Mata2024_Bridges_exitPayoffExpectationContinuous
import Theorems.hex_b3.hex_c3.Thm_Mata2024_Bridges_exitOccupationAtExpClock
import Theorems.hex_d2.hex_bb.Thm_Mata2024_Bridges_exitOccupationCongrOnNonnegative
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q b x C : ℝ) (hq : 0<q) (hx : x∈Ioo 0 b)
    (w : ℝ→ℝ) (hc : ConcaveOn ℝ (Ici 0) w)
    (hB : ∀ x ≥ 0,∀ y ≥ x,0≤w y-w x ∧ w y-w x≤C*(y-x)) :
    ContinuousAt (fun y => exitOccupation M q b y (rightSlope w)) x := by
  let μ := P.prod (expMeasure q)
  letI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  let U (y : ℝ) (ω : Ω) : ℝ≥0∞ := firstAbove (fun t w => y+M.X t w) b ω
  let D (y : ℝ) (ω : Ω) : ℝ≥0∞ := firstBelow (fun t w => y+M.X t w) 0 ω
  let T (y : ℝ) (z : Ω×ℝ) := min (U y z.1) (D y z.1)
  let e (z : Ω×ℝ) : ℝ≥0∞ := z.2.toNNReal
  let f (y : ℝ) := rightSlope w (max 0 y)
  obtain ⟨V,hmV,hV,hVN⟩ := Mata2024.Bridges.baseLevyJointVersionAtExpClock M hM q hq
  obtain ⟨_,hfB,hCh,_⟩ := Mata2024.Bridges.concaveRightSlopes w C hc hB
  have hAnti : Antitone f := by
    intro u v huv
    have H := max_le_max_left 0 huv
    rcases H.eq_or_lt with he|hl
    · exact (congrArg (rightSlope w) he).ge
    · exact (hCh _ (le_max_left 0 u) _ hl).1.trans (hCh _ (le_max_left 0 u) _ hl).2
  have hmf : Measurable f := hAnti.measurable
  have hfb (y : ℝ) : ‖f y‖≤C := by
    have H := hfB _ (le_max_left 0 y)
    change ‖rightSlope w (max 0 y)‖≤C
    rw [Real.norm_of_nonneg H.1]
    exact H.2
  have hcT := Mata2024.Bridges.baseLevyInteriorPassageContinuity M hM b x hx
  have hh : ∀ᵐ z ∂μ,ContinuousAt (fun y => T y z) x :=
    (Measure.quasiMeasurePreserving_fst.ae hcT).mono (fun z hz => hz.1.min hz.2)
  have hmT (y : ℝ) : Measurable (T y) := by
    have H := Mata2024.Bridges.shiftedFirstPassagesMeasurable M b y
    exact (H.1.min H.2).comp measurable_fst
  have hmTx : Measurable (fun ω => min (U x ω) (D x ω)) :=
    let H := Mata2024.Bridges.shiftedFirstPassagesMeasurable M b x
    H.1.min H.2
  have he := Mata2024.Bridges.exponentialClockAvoidsRandomTime P q hq _ hmTx
  have hme : Measurable e := measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal
  have H := Mata2024.Bridges.drawdownCountableAvoidance P (expMeasure q) (fun z => -V z) hmV.neg
    (fun a => (hVN (-a)).mono (fun ω h => h.mono (fun t ht he => ht (neg_eq_iff_eq_neg.mp he))))
    (fun y => -f y) (fun _ _ h => neg_le_neg (hAnti h)) x
  have hGood : ∀ᵐ z ∂μ, ContinuousAt f (x+V z) :=
    H.mono (fun z h => by
      have hh := h.neg
      have fe : -(fun y => -f y)=f := by funext y; exact neg_neg _
      rw [fe,sub_neg_eq_add] at hh
      exact hh)
  have H₀ := Mata2024.Bridges.exitPayoffExpectationContinuous μ T e V hmT hme hmV f hmf C hfb x hh he hGood
  have H₁ (y : ℝ) : (∫ z,if e z<T y z then f (y+V z) else 0 ∂μ)=q*exitOccupation M q b y f := by
    have K := Mata2024.Bridges.exitOccupationAtExpClock M q b y hq f hmf C hfb V hmV hV
    convert K using 1
    apply integral_congr_ae
    apply ae_of_all
    intro z
    by_cases h : e z<T y z
    · simp [e,T,U,D] at h ⊢
    · simp [e,T,U,D] at h ⊢
  change Tendsto (fun y => ∫ z,if e z<T y z then f (y+V z) else 0 ∂μ) (𝓝 x) _ at H₀
  simp_rw [H₁] at H₀
  have h₀ := H₀.const_mul q⁻¹
  have Hf : Tendsto (fun y => exitOccupation M q b y f) (𝓝 x) (𝓝 (exitOccupation M q b x f)) := by
    simpa only [← mul_assoc,inv_mul_cancel₀ hq.ne',one_mul] using h₀
  have E (y : ℝ) (hy : 0≤y) : exitOccupation M q b y f=exitOccupation M q b y (rightSlope w) :=
    Mata2024.Bridges.exitOccupationCongrOnNonnegative M q b y hy f (rightSlope w)
      (fun z hz => by simp only [f,max_eq_right (show 0≤z from hz)])
  change Tendsto _ _ (𝓝 (exitOccupation M q b x (rightSlope w)))
  rw [← E x hx.1.le]
  exact Hf.congr' ((lt_mem_nhds hx.1).mono (fun y hy => E y hy.le))
