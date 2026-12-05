-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_exercise8_1_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:00:18.683511+00:00
-- url     : https://prove2.me/submissions/3fa18471-bcd1-4906-bd83-0250a7172d4e

import Theorems.hex_ef.hex_2f.Thm_Kyprianou_Ch08_StageB_sourceEsscherLatePassageKernelV1
import Theorems.hex_41.hex_bd.Thm_Kyprianou_Ch08_StageB_esscherConditionalLimitFromLateKernelV1
import Theorems.hex_5a.hex_d4.Thm_Kyprianou_Ch08_StageB_strictUpperClockMeasurableV1
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem sourceUpperClockAEMeasurable (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    ∀ a : ℝ, AEMeasurable (tauPlus D.X a) P := by
  obtain ⟨F, A, hX, _⟩ := Kyprianou.Ch08.StageB.source_result81_filtered_avram_model Ω P D ψ hψ
  have hMeas (u : ℝ≥0) : Measurable (A.X u) :=
    (A.adapted u).mono (F.le u) le_rfl
  intro a
  refine (Kyprianou.Ch08.StageB.strictUpperClockMeasurableV1 A.X hMeas A.rightCont a).aemeasurable.congr ?_
  filter_upwards [hX] with ω hω
  unfold tauPlus
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, hω]

private theorem conditionalFromAELateKernel (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (t : ℝ≥0) (A : Set Ω) (hA : NullMeasurableSet A P)
    (L : ℝ → Set Ω) (hL : Monotone L)
    (hLm : ∀ a, NullMeasurableSet (L a) P) (hcover : (⋃ a, L a) =ᵐ[P] univ)
    (hEarly : ∀ a : ℝ, 0 ≤ a → ∀ᵐ ω ∂P,
      ω ∉ L a → tauPlus D.X a ω ≤ (t : WithTop ℝ≥0))
    (hLate : ∀ a : ℝ, 0 ≤ a →
      P ((A ∩ L a) ∩ {ω | tauPlus D.X a ω ≠ ⊤}) =
        ∫⁻ ω in A ∩ L a, ENNReal.ofReal (Real.exp (-(Phi ψ 0 * (a - D.X t ω)))) ∂P) :
    Tendsto (fun a : ℝ =>
      (P (A ∩ {ω | tauPlus D.X a ω ≠ ⊤})).toReal /
        (P {ω | tauPlus D.X a ω ≠ ⊤}).toReal)
      atTop (𝓝 ((esscherFiniteTimeLaw
        (SpectrallyNegativeModel.toData P D) ψ (Phi ψ 0) t) A).toReal) := by
  have hcofinal : (⋃ n : ℕ, L (n : ℝ)) = ⋃ a : ℝ, L a := by
    apply le_antisymm
    · exact iUnion_subset (fun n => subset_iUnion L (n : ℝ))
    · apply iUnion_subset
      intro a
      obtain ⟨n, hn⟩ := exists_nat_ge a
      exact (hL hn).trans (subset_iUnion (fun n : ℕ => L (n : ℝ)) n)
  let N : Set Ω := (⋃ n : ℕ, L (n : ℝ))ᶜ
  have hNm : NullMeasurableSet N P :=
    (NullMeasurableSet.iUnion (fun n : ℕ => hLm (n : ℝ))).compl
  have hNa : ∀ᵐ ω ∂P, ω ∉ N := by
    filter_upwards [hcover] with ω hw
    change (ω ∈ ⋃ a : ℝ, L a) = (ω ∈ (univ : Set Ω)) at hw
    have hw' : ω ∈ ⋃ a : ℝ, L a := hw.mpr (mem_univ ω)
    intro hn
    apply hn
    change ω ∈ ⋃ n : ℕ, L (n : ℝ)
    rw [hcofinal]
    exact hw'
  let L' : ℝ → Set Ω := fun a => L a ∪ N
  have hL' : Monotone L' := fun _ _ hab => union_subset_union (hL hab) Subset.rfl
  have hL'm (a : ℝ) : NullMeasurableSet (L' a) P := (hLm a).union hNm
  have hL'cover : (⋃ a : ℝ, L' a) = univ := by
    ext ω
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hw : ω ∈ ⋃ n : ℕ, L (n : ℝ)
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hw
      exact ⟨(n : ℝ), Or.inl hn⟩
    · exact ⟨0, Or.inr hw⟩
  have hEq (a : ℝ) : (A ∩ L' a : Set Ω) =ᵐ[P] (A ∩ L a : Set Ω) := by
    filter_upwards [hNa] with ω hw
    change (ω ∈ A ∧ (ω ∈ L a ∨ ω ∈ N)) = (ω ∈ A ∧ ω ∈ L a)
    simp [hw]
  refine Kyprianou.Ch08.StageB.esscherConditionalLimitFromLateKernelV1
    Ω P D ψ hψ t A hA L' hL' hL'm hL'cover
    (fun a _ => sourceUpperClockAEMeasurable Ω P D ψ hψ a) ?_ ?_
  · intro a ha
    filter_upwards [hEarly a ha] with ω hw hω
    exact hw (fun hm => hω (Or.inl hm))
  · intro a ha
    have hEvent : ((A ∩ L' a) ∩ {ω | tauPlus D.X a ω ≠ ⊤} : Set Ω) =ᵐ[P]
        ((A ∩ L a) ∩ {ω | tauPlus D.X a ω ≠ ⊤} : Set Ω) := by
      filter_upwards [hEq a] with ω hw
      change (ω ∈ A ∩ L' a ∧ tauPlus D.X a ω ≠ ⊤) =
        (ω ∈ A ∩ L a ∧ tauPlus D.X a ω ≠ ⊤)
      exact congrArg (fun p : Prop => p ∧ tauPlus D.X a ω ≠ ⊤) hw
    rw [measure_congr hEvent, Measure.restrict_congr_set (hEq a)]
    exact hLate a ha


theorem solution : Kyprianou.Ch08.StageB.sourceCertificate_exercise8_1 := by
  intro Ω mΩ P hP D ψ F hψ hF _ t A hA
  obtain ⟨L, hL, hLm, hcover, hEarly, hLate⟩ :=
    Kyprianou.Ch08.StageB.sourceEsscherLatePassageKernelV1 Ω P D F hF ψ hψ t A hA
  exact conditionalFromAELateKernel Ω P D ψ hψ t A
    ((F.le t) _ hA).nullMeasurableSet L hL hLm hcover hEarly hLate
