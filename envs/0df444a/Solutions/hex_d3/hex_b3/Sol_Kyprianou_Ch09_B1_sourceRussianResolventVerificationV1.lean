-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianResolventVerificationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:52:20.772171+00:00
-- url     : https://prove2.me/submissions/da54c35f-d5bb-4115-a63d-39c02c8f4a55

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- Original-measure Russian verification from the discounted candidate.
The resolvent inequality and equality are needed only for the scale
candidate, not assumed for the raw reward or the stopping value. -/
private theorem privateRussianVerification {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x z : ℝ) (W : ℝ → ℝ) (hq : 0 ≤ q)
    (hW : ContinuousOn W (Ici 0)) (hWp : ∀ y ≥ 0, 0 ≤ W y)
    (τstar : Ω → WithTop ℝ≥0) (hτstar : AdmissibleFiniteStop P F τstar)
    (hHit : ∀ᵐ w ∂P, z ≤ max x (pathSupAt X (τstar w) w) -
      X ((τstar w).untopD 0) w)
    (hGainInt : ∀ τ, AdmissibleFiniteStop P F τ → Integrable (russianGain X q x τ) P) :
    let V := Real.exp x * scaleZ q W (z - x)
    let C := fun (τ : Ω → WithTop ℝ≥0) (w : Ω) =>
      russianGain X q x τ w * scaleZ q W
        (z - (max x (pathSupAt X (τ w) w) - X ((τ w).untopD 0) w))
    (∀ τ, AdmissibleFiniteStop P F τ → Integrable (C τ) P ∧ ∫ w, C τ w ∂P ≤ V) →
    (∫ w, C τstar w ∂P) = V →
    russianValue P F X q x = V ∧ (∫ w, russianGain X q x τstar w ∂P) = V := by
  intro V C hRes hEq
  obtain ⟨_, hZneg, hZpos⟩ := sourceRussianScaleZBasicV1 q W hq hW hWp
  have hDom (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleFiniteStop P F τ) :
      (∫ w, russianGain X q x τ w ∂P) ≤ V := by
    refine (integral_mono_ae (hGainInt τ hτ) (hRes τ hτ).1 ?_).trans (hRes τ hτ).2
    filter_upwards with w
    have h0 : 0 ≤ russianGain X q x τ w := by
      unfold russianGain
      split
      · rfl
      · exact Real.exp_nonneg _
    change russianGain X q x τ w ≤ russianGain X q x τ w * scaleZ q W
      (z - (max x (pathSupAt X (τ w) w) - X ((τ w).untopD 0) w))
    exact le_mul_of_one_le_right h0 (hZpos _)
  have hOpt : (∫ w, russianGain X q x τstar w ∂P) = V := by
    calc
      (∫ w, russianGain X q x τstar w ∂P) = ∫ w, C τstar w ∂P := by
        apply integral_congr_ae
        filter_upwards [hHit] with w hw
        change russianGain X q x τstar w = russianGain X q x τstar w * scaleZ q W
          (z - (max x (pathSupAt X (τstar w) w) - X ((τstar w).untopD 0) w))
        rw [hZneg _ (sub_nonpos.mpr hw), mul_one]
      _ = V := hEq
  let A : Set ℝ := {a : ℝ | ∃ τ : Ω → WithTop ℝ≥0, AdmissibleFiniteStop P F τ ∧
    a = ∫ w, russianGain X q x τ w ∂P}
  have hU : ∀ a ∈ A, a ≤ V := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact hDom τ hτ
  have hV : V ∈ A := ⟨τstar, hτstar, hOpt.symm⟩
  refine ⟨?_, hOpt⟩
  change sSup A = V
  exact le_antisymm (csSup_le ⟨V, hV⟩ hU) (le_csSup ⟨V, hU⟩ hV)

/-- Verification of the Russian value from its genuine nonnegative
clock-tail resolvent. The full clock integral is an upper bound for
each suffix, and first crossing loses no pre-stop reward. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x z : ℝ) (W : ℝ → ℝ) (hq : 0 ≤ q)
    (hW : ContinuousOn W (Ici 0)) (hWp : ∀ y ≥ 0, 0 ≤ W y)
    (ν : Measure ℝ) (K : Ω → ℝ → ℝ≥0∞)
    (τstar : Ω → WithTop ℝ≥0) (hτstar : AdmissibleFiniteStop P F τstar)
    (hHit : ∀ᵐ w ∂P, z ≤ max x (pathSupAt X (τstar w) w) -
      X ((τstar w).untopD 0) w)
    (hGainInt : ∀ τ, AdmissibleFiniteStop P F τ → Integrable (russianGain X q x τ) P) :
    let V := Real.exp x * scaleZ q W (z - x)
    let C := fun (τ : Ω → WithTop ℝ≥0) (w : Ω) =>
      russianGain X q x τ w * scaleZ q W
        (z - (max x (pathSupAt X (τ w) w) - X ((τ w).untopD 0) w))
    let Tail := fun (τ : Ω → WithTop ℝ≥0) =>
      ∫⁻ w, ∫⁻ t in Ioi ((τ w).untopD (0 : ℝ≥0)).val, K w t ∂ν ∂P
    (∀ τ, AdmissibleFiniteStop P F τ → AEMeasurable (C τ) P) →
    (∀ τ, AdmissibleFiniteStop P F τ → Tail τ = ∫⁻ w, ENNReal.ofReal (C τ w) ∂P) →
    (∫⁻ w, ∫⁻ t, K w t ∂ν ∂P) = ENNReal.ofReal V →
    (∀ᵐ w ∂P, (∫⁻ t in Ioi ((τstar w).untopD (0 : ℝ≥0)).val, K w t ∂ν) =
      ∫⁻ t, K w t ∂ν) →
    russianValue P F X q x = V ∧ (∫ w, russianGain X q x τstar w ∂P) = V := by
  intro V C Tail hCm hFactor hFull hBefore
  have hZpos := (sourceRussianScaleZBasicV1 q W hq hW hWp).2.2
  have hV : 0 ≤ V := mul_nonneg (Real.exp_nonneg _) (zero_le_one.trans (hZpos _))
  have hC0 (τ : Ω → WithTop ℝ≥0) (w : Ω) : 0 ≤ C τ w := by
    have hG : 0 ≤ russianGain X q x τ w := by
      unfold russianGain
      split
      · rfl
      · exact Real.exp_nonneg _
    exact mul_nonneg hG (zero_le_one.trans (hZpos _))
  have hTailLo (τ : Ω → WithTop ℝ≥0) :
      Tail τ ≤ ∫⁻ w, ∫⁻ t, K w t ∂ν ∂P := by
    exact lintegral_mono (fun w => setLIntegral_le_lintegral _ _)
  have hCI (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleFiniteStop P F τ) : Integrable (C τ) P := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hCm τ hτ).aestronglyMeasurable
      (Eventually.of_forall (hC0 τ))).1
    rw [← hFactor τ hτ]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hTailLo τ).trans_eq hFull)
  have hU (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleFiniteStop P F τ) :
      Integrable (C τ) P ∧ (∫ w, C τ w ∂P) ≤ V := by
    refine ⟨hCI τ hτ, (ENNReal.ofReal_le_ofReal_iff hV).1 ?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal (hCI τ hτ) (Eventually.of_forall (hC0 τ)),
      ← hFactor τ hτ, ← hFull]
    exact hTailLo τ
  have hE : (∫ w, C τstar w ∂P) = V := by
    have hh : Tail τstar = ∫⁻ w, ∫⁻ t, K w t ∂ν ∂P := lintegral_congr_ae hBefore
    have he := (hFactor τstar hτstar).symm.trans (hh.trans hFull)
    rw [← ofReal_integral_eq_lintegral_ofReal (hCI τstar hτstar)
      (Eventually.of_forall (hC0 τstar))] at he
    have he' := congrArg ENNReal.toReal he
    simpa only [ENNReal.toReal_ofReal (integral_nonneg (hC0 τstar)), ENNReal.toReal_ofReal hV] using he'
  exact privateRussianVerification P F X q x z W hq hW hWp τstar hτstar hHit hGainInt hU hE
