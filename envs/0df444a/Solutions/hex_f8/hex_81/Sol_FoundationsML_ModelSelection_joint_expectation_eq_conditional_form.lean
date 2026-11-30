-- Prove2me | solution 1 for FoundationsML.ModelSelection.joint_expectation_eq_conditional_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:05:36.345338+00:00
-- url     : https://prove2.me/submissions/815bc548-9186-4561-9623-2b2b00e0d1f9

import Mathlib

open MeasureTheory Set

namespace FoundationsML.ModelSelection.JNTAux

lemma restrict_eq_map {X : Type*} [MeasurableSpace X] (DX : Measure X) (ρ : X → ℝ)
    (D : Measure (X × Bool)) (b : Bool)
    (hb : ∀ A, MeasurableSet A → D (A ×ˢ {b}) = ∫⁻ x in A, ENNReal.ofReal (ρ x) ∂DX) :
    D.restrict (univ ×ˢ {b}) =
      (DX.withDensity (fun x => ENNReal.ofReal (ρ x))).map (fun x => (x, b)) := by
  have hι : Measurable (fun x : X => (x, b)) := measurable_id.prodMk measurable_const
  ext S hS
  rw [Measure.restrict_apply hS, Measure.map_apply hι hS, withDensity_apply _ (hι hS)]
  have e : S ∩ univ ×ˢ {b} = ((fun x : X => (x, b)) ⁻¹' S) ×ˢ {b} := by
    ext ⟨x, c⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, mem_singleton_iff, true_and, mem_preimage]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
  rw [e, hb _ (hι hS)]

lemma lint_le_one {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (ρ : X → ℝ) (hρ : ∀ x, ρ x ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (ρ x) ∂DX ≤ 1 := by
  calc ∫⁻ x, ENNReal.ofReal (ρ x) ∂DX ≤ ∫⁻ _x, 1 ∂DX :=
        lintegral_mono fun x => ENNReal.ofReal_le_one.mpr (hρ x)
    _ = 1 := by simp

lemma integral_piece {X : Type*} [MeasurableSpace X] (DX : Measure X) (ρ : X → ℝ)
    (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (g : X × Bool → ℝ) (hg : Measurable g) (b : Bool) :
    ∫ p, g p ∂((DX.withDensity (fun x => ENNReal.ofReal (ρ x))).map (fun x => (x, b))) =
      ∫ x, ρ x * g (x, b) ∂DX := by
  have hι : Measurable (fun x : X => (x, b)) := measurable_id.prodMk measurable_const
  rw [integral_map hι.aemeasurable hg.aestronglyMeasurable]
  have := integral_withDensity_eq_integral_smul (μ := DX) (f := fun x => (ρ x).toNNReal)
    hρm.real_toNNReal (fun x => g (x, b))
  simp only [ENNReal.ofReal] at *
  rw [this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (hρ0 x)]

end FoundationsML.ModelSelection.JNTAux

open FoundationsML.ModelSelection.JNTAux in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (D : Measure (X × Bool))
    (hD_pos : ∀ A, MeasurableSet A → D (A ×ˢ {true}) = ∫⁻ x in A, ENNReal.ofReal (η x) ∂DX)
    (hD_neg : ∀ A, MeasurableSet A →
      D (A ×ˢ {false}) = ∫⁻ x in A, ENNReal.ofReal (1 - η x) ∂DX)
    (g : X × Bool → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ p, |g p| ≤ M) :
    ∫ p, g p ∂D = ∫ x, (η x * g (x, true) + (1 - η x) * g (x, false)) ∂DX := by
  have hT : MeasurableSet (univ ×ˢ {true} : Set (X × Bool)) :=
    MeasurableSet.univ.prod (measurableSet_singleton _)
  have hTc : (univ ×ˢ {true} : Set (X × Bool))ᶜ = univ ×ˢ {false} := by
    ext ⟨x, c⟩; cases c <;> simp
  have hfin : IsFiniteMeasure D := by
    refine ⟨?_⟩
    rw [← measure_add_measure_compl hT, hTc, hD_pos _ MeasurableSet.univ,
      hD_neg _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · exact (lint_le_one DX η (fun x => (hη x).2)).trans_lt ENNReal.one_lt_top
    · exact (lint_le_one DX (fun x => 1 - η x) (fun x => by linarith [(hη x).1])).trans_lt
        ENNReal.one_lt_top
  have hgi : Integrable g D :=
    Integrable.of_bound hg.aestronglyMeasurable M (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hM p)
  rw [← integral_add_compl hT hgi, hTc,
    restrict_eq_map DX η D true (fun A hA => hD_pos A hA),
    restrict_eq_map DX (fun x => 1 - η x) D false (fun A hA => hD_neg A hA),
    integral_piece DX η hη_meas (fun x => (hη x).1) g hg true,
    integral_piece DX (fun x => 1 - η x) (measurable_const.sub hη_meas)
      (fun x => by linarith [(hη x).2]) g hg false]
  have hbd : ∀ (ρ : X → ℝ) (b : Bool), Measurable ρ → (∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1) →
      Integrable (fun x => ρ x * g (x, b)) DX := by
    intro ρ b hρ hρ1
    have hgb : Measurable (fun x => g (x, b)) := hg.comp (measurable_id.prodMk measurable_const)
    refine Integrable.of_bound (hρ.mul hgb).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ1 x).1]
    calc ρ x * |g (x, b)| ≤ 1 * |g (x, b)| :=
          mul_le_mul_of_nonneg_right (hρ1 x).2 (abs_nonneg _)
      _ ≤ M := by rw [one_mul]; exact hM _
  rw [← integral_add (hbd η true hη_meas hη)
    (hbd (fun x => 1 - η x) false (measurable_const.sub hη_meas)
      (fun x => ⟨by linarith [(hη x).2], by linarith [(hη x).1]⟩))]
