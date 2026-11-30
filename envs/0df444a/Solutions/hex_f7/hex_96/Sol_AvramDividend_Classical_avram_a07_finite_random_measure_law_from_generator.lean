-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_finite_random_measure_law_from_generator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:38:44.24112+00:00
-- url     : https://prove2.me/submissions/cd989c68-beb1-4dbd-b7d1-f038f9431aa2

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set MeasurableSpace
open scoped ENNReal
noncomputable section

/-- On finite random measures, the joint law of evaluations on a generating pi-system
containing the whole space determines the law as a measure-valued random variable. -/
theorem solution
    {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E]
    (P : Measure Ω₁) (Q : Measure Ω₂) (M : Ω₁ → Measure E) (N : Ω₂ → Measure E)
    (hM : Measurable M) (hN : Measurable N)
    (hMf : ∀ ω, M ω univ < ⊤) (hNf : ∀ ω, N ω univ < ⊤)
    (S : Set (Set E)) (hgen : (inferInstance : MeasurableSpace E) = generateFrom S)
    (hpi : IsPiSystem S) (hu : univ ∈ S)
    (hLaw : P.map (fun ω (A : S) => M ω A.1) =
      Q.map (fun ω (A : S) => N ω A.1)) :
    P.map M = Q.map N := by
  let F := {μ : Measure E // μ univ < ⊤}
  let ev : F → (S → ℝ≥0∞) := fun μ A => μ.1 A.1
  have hEv : Measurable[MeasurableSpace.comap ev inferInstance] ev :=
    Measurable.of_comap_le le_rfl
  have hval : Measurable[MeasurableSpace.comap ev inferInstance]
      (fun μ : F => μ.1) := by
    let (μ : F) : IsFiniteMeasure μ.1 := ⟨μ.2⟩
    apply Measurable.measure_of_isPiSystem hgen hpi
    · intro A hA
      exact (measurable_pi_apply (⟨A,hA⟩ : S)).comp hEv
    · exact (measurable_pi_apply (⟨univ,hu⟩ : S)).comp hEv
  have hSm (A : S) : MeasurableSet A.1 := by
    change @MeasurableSet E (inferInstance : MeasurableSpace E) A.1
    rw [hgen]
    exact measurableSet_generateFrom A.2
  have hMcoord : Measurable (fun ω (A : S) => M ω A.1) :=
    measurable_pi_lambda _ fun A => (Measure.measurable_coe (hSm A)).comp hM
  have hNcoord : Measurable (fun ω (A : S) => N ω A.1) :=
    measurable_pi_lambda _ fun A => (Measure.measurable_coe (hSm A)).comp hN
  ext1 C hC
  obtain ⟨D,hD,hEq⟩ := measurableSet_comap.mp (hval hC)
  have hPreM : (fun ω (A : S) => M ω A.1) ⁻¹' D = M ⁻¹' C := by
    ext ω
    exact Set.ext_iff.mp hEq (⟨M ω,hMf ω⟩ : F)
  have hPreN : (fun ω (A : S) => N ω A.1) ⁻¹' D = N ⁻¹' C := by
    ext ω
    exact Set.ext_iff.mp hEq (⟨N ω,hNf ω⟩ : F)
  have hh := congrArg (fun μ : Measure (S → ℝ≥0∞) => μ D) hLaw
  rw [Measure.map_apply hMcoord hD,Measure.map_apply hNcoord hD,hPreM,hPreN] at hh
  rw [Measure.map_apply hM hC,Measure.map_apply hN hC]
  exact hh
