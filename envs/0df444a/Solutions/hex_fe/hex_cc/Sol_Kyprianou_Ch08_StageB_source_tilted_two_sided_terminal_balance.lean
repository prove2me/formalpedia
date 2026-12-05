-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_tilted_two_sided_terminal_balance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:43:02.285833+00:00
-- url     : https://prove2.me/submissions/a4d7f6d7-9f64-4f80-96b8-af76e4291748

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_a6.hex_94.Thm_Kyprianou_Ch08_StageB_source_tilted_two_sided_bounded_balance
import Theorems.hex_82.hex_13.Thm_Kyprianou_Ch08_StageB_source_tilted_bounded_value_integrable
import Theorems.hex_6c.hex_b9.Thm_Kyprianou_Ch08_StageB_source_two_sided_exit_finite
import Theorems.hex_ca.hex_a8.Thm_Kyprianou_Ch08_StageB_source_killed_exponential_occupation
import Theorems.hex_35.hex_e5.Thm_Kyprianou_Ch08_StageB_two_sided_terminal_limit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 m) (hF : HasCompletedNaturalFiltration P D F)
    (hFx : ∀ t, Measurable (D.X t))
    (ψ : ℝ → ℝ) (hψ : IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (q θ r b : ℝ) (hq : 0 ≤ q) (hb : 0 < b) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hθ : Integrable (fun w => Real.exp (θ * D.X 1 w)) P)
    (hτ : MeasureTheory.IsStoppingTime F (fun w => min (tauMinus (shifted D.X r) 0 w)
      (tauPlus (shifted D.X r) b w))) :
    let τ : Ω → ℝ≥0∞ := fun w => min (tauMinus (shifted D.X r) 0 w) (tauPlus (shifted D.X r) b w)
    let V := fun (s : ℝ≥0) w => Real.exp (-q * (s : ℝ) + θ * (r + D.X s w))
    let T := fun w => if τ w = ⊤ then 0 else V (τ w).toNNReal w
    Integrable T P ∧
      (∫ w, T w ∂P) =
        Real.exp (θ * r) + (ψ θ - q) * ∫ y in (0 : ℝ)..b,
          Real.exp (θ*y) * killedIntervalDensity (W q) b r y := by
  intro τ V T
  let C := Real.exp (|θ| *b)
  let Y := shifted D.X r
  let G := fun s : ℝ => ∫ w in {w | (s.toNNReal : WithTop ℝ≥0) < τ w}, V s.toNNReal w ∂P
  obtain ⟨hOccI,hOccEq⟩ := source_killed_exponential_occupation Ω P D ψ hψ.1 W hW q θ r b hq hb hr hrb
  change IntegrableOn G (Ioi (0 : ℝ)) volume at hOccI
  change (∫ s in Ioi (0 : ℝ), G s) = ∫ y in (0 : ℝ)..b,
    Real.exp (θ*y) * killedIntervalDensity (W q) b r y at hOccEq
  have hV (t : ℝ≥0) : Measurable (V t) :=
    Real.measurable_exp.comp (measurable_const.add (measurable_const.mul (measurable_const.add (hFx t))))
  have hVn (t : ℝ≥0) (w : Ω) : 0 ≤ V t w := Real.exp_nonneg _
  have hBound (n : ℕ) (w : Ω) (hw : (n : ℝ≥0∞) < τ w) : V n w ≤ C := by
    let t : ℝ≥0 := n
    have he : Y t w ∈ Icc (0 : ℝ) b := by
      change (t : WithTop ℝ≥0) < min (tauMinus Y 0 w) (tauPlus Y b w) at hw
      by_cases ht : t = 0
      · simp [t,Y,shifted,ht,D.levy.start_zero,hr,hrb]
      · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
        refine ⟨le_of_not_gt fun hd => (lt_min_iff.mp hw).1.not_ge (sInf_le ⟨t,htpos,rfl,hd⟩),
          le_of_not_gt fun hu => (lt_min_iff.mp hw).2.not_ge (sInf_le ⟨t,htpos,rfl,hu⟩)⟩
    apply Real.exp_le_exp.mpr
    have hrb := (mul_le_mul_of_nonneg_right (le_abs_self θ) he.1).trans
      (mul_le_mul_of_nonneg_left he.2 (abs_nonneg θ))
    change -q * (t : ℝ) + θ * Y t w ≤ |θ| *b
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.coe_nonneg)).trans hrb
  obtain ⟨F',A,hAX,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ.1
  let YA := shifted A.X r
  let τA : Ω → ℝ≥0∞ := fun w => min (tauMinus YA 0 w) (tauPlus YA b w)
  have hYm (t : ℝ≥0) : Measurable (YA t) := measurable_const.add A.adapted.measurable
  have hYr (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => YA s w) (Ici t) t :=
    continuousWithinAt_const.add (A.rightCont w t)
  have hJA := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation YA hYm hYr
  have hτAm : Measurable τA :=
    ((strict_passage_extended_clocks_measurable YA 0 hYm hYr).2).min
      ((strict_passage_extended_clocks_measurable YA b hYm hYr).1)
  have hEq : τA =ᵐ[P] τ := hAX.mono fun w hw => by simp only [τA,τ,YA,shifted,tauMinus,tauPlus,hw]
  have hτm : Measurable τ := (hτAm.aemeasurable.congr hEq).nullMeasurable.measurable_of_complete
  have hfin : ∀ᵐ w ∂P, τ w ≠ ⊤ :=
    source_two_sided_exit_finite Ω P D ψ hψ.1 W hW r b hb hr hrb
  have hTerminalM : AEStronglyMeasurable T P := by
    let T' := fun w => if τ w = ⊤ then 0 else
      Real.exp (-q * ((τ w).toNNReal : ℝ) + θ * YA (τ w).toNNReal w)
    have hTme : Measurable (fun w => (τ w).toNNReal) := ENNReal.measurable_toNNReal.comp hτm
    have hTermA : Measurable T' := Measurable.ite (measurableSet_eq_fun hτm measurable_const)
      measurable_const (Real.measurable_exp.comp ((measurable_const.mul
        (measurable_coe_nnreal_real.comp hTme)).add
        (measurable_const.mul (hJA.comp (hTme.prodMk measurable_id)))))
    exact hTermA.aestronglyMeasurable.congr (hAX.mono fun w hw => by simp [T',T,V,YA,shifted,hw])
  let ρ (n : ℕ) (w : Ω) := (min (τ w) (n : ℝ≥0∞)).toNNReal
  have hρeq (n : ℕ) (w : Ω) : (ρ n w : ℝ≥0∞) = min (τ w) (n : ℝ≥0∞) :=
    ENNReal.coe_toNNReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne
  have hρ (n : ℕ) : MeasureTheory.IsStoppingTime F (fun w => (ρ n w : WithTop ℝ≥0)) := by
    have he : (fun w => (ρ n w : WithTop ℝ≥0)) =
        fun w => min (min (tauMinus (shifted D.X r) 0 w) (tauPlus (shifted D.X r) b w))
          ((n : ℝ≥0) : WithTop ℝ≥0) := funext (hρeq n)
    rw [he]
    exact hτ.min_const (n : ℝ≥0)
  have hρn (n : ℕ) (w : Ω) : ρ n w ≤ (n : ℝ≥0) := ENNReal.coe_le_coe.mp
    ((hρeq n w).trans_le (min_le_right _ _))
  have hI (n : ℕ) : Integrable (fun w => V (ρ n w) w) P :=
    source_tilted_bounded_value_integrable Ω P D F hF ψ hψ q θ r hθ n (ρ n) (hρ n) (hρn n)
  have hVal (n : ℕ) : (∫ w, V (ρ n w) w ∂P) = Real.exp (θ*r) +
      (ψ θ-q) * ∫ s in (0 : ℝ)..(n : ℝ), G s := by
    have hh := source_tilted_two_sided_bounded_balance Ω P D F hF ψ hψ q θ r b hθ n hτ
    convert hh using 3 <;> (dsimp [τ,ρ,V,G]; rfl)
  have ht := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hOccI
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hvlim : Tendsto (fun n => ∫ w, V (ρ n w) w ∂P) atTop
      (𝓝 (Real.exp (θ*r) + (ψ θ-q) * ∫ s in Ioi (0 : ℝ), G s)) := by
    simpa only [hVal] using (ht.const_mul (ψ θ-q)).const_add (Real.exp (θ*r))
  obtain ⟨hTI,hEqT⟩ := two_sided_terminal_limit P τ hτm hfin V hV hVn C (Real.exp_nonneg _) hBound
    hTerminalM hI _ hvlim
  exact ⟨hTI, by rw [hEqT,hOccEq]⟩
