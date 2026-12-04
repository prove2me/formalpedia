-- Prove2me | solution 1 for Kyprianou.Ch07.recurrentDiscreteGreenBoundaryReciprocalNotIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:35:33.857753+00:00
-- url     : https://prove2.me/submissions/3503c724-d626-43e5-9e32-ed3f976d4f8f

import Theorems.hex_7f.hex_0c.Thm_Kyprianou_Ch07_recurrentDiscreteGreenForcesAbelMassDivergenceV1
import Theorems.hex_c9.hex_00.Thm_Kyprianou_Ch07_fourthOrderSpectralPerturbationPreservesBoundaryAndAbelV1
import Theorems.hex_13.hex_25.Thm_Kyprianou_Ch07_realWalkCharacteristicQuadraticLowerBoundV1
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Theorems.hex_99.hex_43.Thm_Kyprianou_Ch07_realNonDiracLawAdmitsFourthOrderSmoothingV1
import Theorems.hex_b1.hex_f5.Thm_Kyprianou_Ch07_smoothedIidWalkAbelDivergenceExcludesBoundaryIntegrabilityV1
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false


theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (hn : M ≠ Measure.dirac 0)
    (hf : ¬ ∃ a : ℝ, 0 < a ∧
      (∑' n : ℕ, (Measure.pi (fun _ : Fin (n+1) => M)) {z | |∑ i, z i| < a}) < ⊤)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ IntegrableOn (fun θ => ((1-charFun M θ)⁻¹).re) (Ioo (-δ) δ) volume := by
  have nonzeroDiracWalkSmallGreenMassZeroV1 (a : ℝ) (ha : a ≠ 0) :
      (∑' n : ℕ, (Measure.pi (fun _ : Fin (n+1) => Measure.dirac a))
        {z | |∑ i, z i| < |a|}) = 0 := by
    have he (n : ℕ) : (Measure.pi (fun _ : Fin (n+1) => Measure.dirac a))
        {z | |∑ i, z i| < |a|} = 0 := by
      let μ := Measure.pi (fun _ : Fin (n+1) => Measure.dirac a)
      have hx (i : Fin (n+1)) : ∀ᵐ z ∂μ, z i = a := by
        have hp := measurePreserving_eval (fun _ : Fin (n+1) => Measure.dirac a) i
        have hh : ∀ᵐ x ∂Measure.dirac a, x = a := by simp
        rw [← hp.map_eq] at hh
        exact (ae_map_iff hp.measurable.aemeasurable
          (show MeasurableSet {x : ℝ | x=a} from measurableSet_singleton a)).mp hh
      have hz : ∀ᵐ z ∂μ, ∀ i, z i = a := ae_all_iff.mpr hx
      have hA : {z : Fin (n+1) → ℝ | |∑ i, z i| < |a|} =ᵐ[μ] (∅ : Set (Fin (n+1) → ℝ)) := by
        filter_upwards [hz] with z hz
        change (|∑ i, z i| < |a|) = (z ∈ (∅ : Set (Fin (n+1) → ℝ)))
        simp only [hz,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,abs_mul,
          Nat.abs_cast,Set.mem_empty_iff_false,eq_false,not_lt]
        have hn : (1:ℝ) ≤ ↑(n+1) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
        have h := mul_le_mul_of_nonneg_right hn (abs_nonneg a)
        exact eq_false (not_lt_of_ge (by simpa only [one_mul] using h))
      exact (measure_congr hA).trans measure_empty
    simp [he]
  intro hInt
  have hgreen (a : ℝ) (ha : 0 < a) :
      (∑' n : ℕ, (Measure.pi (fun _ : Fin (n+1) => M)) {z | |∑ i, z i| < a}) = ⊤ := by
    by_contra h
    exact hf ⟨a,ha,lt_top_iff_ne_top.mpr h⟩
  have hnd (x : ℝ) : M ≠ Measure.dirac x := by
    intro h
    have hx : x ≠ 0 := by intro he; exact hn (he ▸ h)
    have hh := hgreen |x| (abs_pos.mpr hx)
    rw [h, nonzeroDiracWalkSmallGreenMassZeroV1 x hx] at hh
    norm_num at hh
  obtain ⟨N,hN,⟨C,hC,hClose⟩,hGlobal⟩ := Kyprianou.Ch07.realNonDiracLawAdmitsFourthOrderSmoothingV1 M hnd
  letI : IsProbabilityMeasure N := hN
  have hN0 : N ≠ Measure.dirac 0 := by
    intro he
    obtain ⟨q,hq0,hq,hqU⟩ := hGlobal 1 (by norm_num)
    have h := hqU 1 (by norm_num)
    rw [he,charFun_apply_real] at h
    have h1 : ‖∫ x : ℝ, Complex.exp (((1:ℝ):ℂ)*(x:ℂ)*Complex.I) ∂Measure.dirac 0‖ = 1 := by
      simp
    exact (not_le_of_gt hq) (h1 ▸ h)
  obtain ⟨eM,c,heM,hc,hMloc⟩ := Kyprianou.Ch07.realWalkCharacteristicQuadraticLowerBoundV1 M hn
  obtain ⟨eN,d,heN,hd,hNloc⟩ := Kyprianou.Ch07.realWalkCharacteristicQuadraticLowerBoundV1 N hN0
  let ρ := min (δ/2) (min (eM/2) (min (eN/2) 1))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) zero_lt_one))
  have hρδ : ρ ≤ δ := (min_le_left _ _).trans (by linarith)
  have hρM : ρ < eM := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hρN : ρ < eN := ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hW (θ : ℝ) (hθ : θ ∈ Icc (-ρ) ρ) :
      c*θ^2 ≤ (1-charFun M θ).re ∧ d*θ^2 ≤ (1-charFun N θ).re := by
    have hq := abs_le.mpr hθ
    simpa only [Complex.sub_re,Complex.one_re] using
      And.intro (hMloc θ (hq.trans_lt hρM)) (hNloc θ (hq.trans_lt hρN))
  have hC' (θ : ℝ) (hθ : θ ∈ Icc (-ρ) ρ) :
      ‖charFun M θ-charFun N θ‖ ≤ C*θ^4 :=
    hClose θ ((abs_le.mpr hθ).trans hρ1)
  let r := fun n : ℕ => 1-1/((n:ℝ)+2)
  have hr (n : ℕ) : 1/2 ≤ r n ∧ r n < 1 := by
    have hp : 0 < (n:ℝ)+2 := by positivity
    have hle : 1/((n:ℝ)+2) ≤ 1/2 :=
      (div_le_div_iff₀ hp (by norm_num)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hpos : 0 < 1/((n:ℝ)+2) := by positivity
    dsimp [r]; constructor <;> linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    have hg := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    convert (tendsto_const_nhds (x := (1:ℝ))).sub hg using 1
    · funext n; dsimp [r]; push_cast; ring
    · simp
  have hDM := Kyprianou.Ch07.recurrentDiscreteGreenForcesAbelMassDivergenceV1 M hgreen ρ hρ r
    (fun n => ⟨by linarith [(hr n).1],(hr n).2⟩) hrt
  have htransfer := Kyprianou.Ch07.fourthOrderSpectralPerturbationPreservesBoundaryAndAbelV1
    (charFun M) (charFun N) continuous_charFun continuous_charFun
    (fun θ => norm_charFun_le_one θ) (fun θ => norm_charFun_le_one θ)
    (by simp [Measure.real]) ρ c d C hρ hc hd hC hW hC' r hr
  have hDN := htransfer.2 hDM
  have hI : IntegrableOn (fun θ => ((1-charFun M θ)⁻¹).re) (Ioo (-ρ) ρ) volume :=
    hInt.mono_set (fun θ hθ => abs_lt.mp ((abs_lt.mpr hθ).trans_le hρδ))
  have hIN := htransfer.1.mp hI
  exact Kyprianou.Ch07.smoothedIidWalkAbelDivergenceExcludesBoundaryIntegrabilityV1 N hGlobal ρ hρ r hr hrt hDN hIN

