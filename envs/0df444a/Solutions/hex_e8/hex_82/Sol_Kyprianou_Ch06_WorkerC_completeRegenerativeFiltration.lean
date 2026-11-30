-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.completeRegenerativeFiltration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:18:38.32168+00:00
-- url     : https://prove2.me/submissions/fe6963c6-1ba0-4c1e-9247-d306af0842c6

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Completing a regenerative filtration by ambient null events permits
adaptedness and regeneration to transfer to simultaneous a.e. versions. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [P.IsComplete]
    (G : NNReal → MeasurableSpace Omega) (hG : Monotone G) (hGm : ∀ t, G t ≤ m)
    (Z Y : NNReal → Omega → NNReal × NNReal)
    (R S : NNReal → Set Omega)
    (hZ : ∀ t, @Measurable Omega (NNReal × NNReal) (G t) inferInstance (Z t))
    (hR : ∀ t, MeasurableSet[G t] (R t))
    (hZY : ∀ t, Z t =ᵐ[P] Y t) (hRS : ∀ t, R t =ᵐ[P] S t)
    (hReg : ∀ s t, ∀ D : Set Omega, MeasurableSet[G s] D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
        P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) :
    ∃ H : NNReal → MeasurableSpace Omega,
      Monotone H ∧ (∀ t, H t ≤ m) ∧
      (∀ t, @Measurable Omega (NNReal × NNReal) (H t) inferInstance (Y t)) ∧
      (∀ t, MeasurableSet[H t] (S t)) ∧
      (∀ s t, ∀ D : Set Omega, MeasurableSet[H s] D →
        ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ S (s+t) ∩ {w | Y (s+t) w - Y s w ∈ B}) =
          P (D ∩ S s) * P (S t ∩ Y t ⁻¹' B)) := by
  classical
  let H (t : NNReal) : MeasurableSpace Omega :=
    { MeasurableSet' := fun A => ∃ B : Set Omega, MeasurableSet[G t] B ∧ A =ᵐ[P] B
      measurableSet_empty := ⟨∅,@MeasurableSet.empty Omega (G t),EventuallyEq.rfl⟩
      measurableSet_compl := by
        rintro A ⟨B,hB,hAB⟩
        refine ⟨Bᶜ,hB.compl,?_⟩
        filter_upwards [hAB] with w hw
        change (¬ w ∈ A) = (¬ w ∈ B)
        rw [show (w ∈ A) = (w ∈ B) from hw]
      measurableSet_iUnion := by
        intro A hA
        choose B hB hAB using hA
        refine ⟨⋃ n, B n,MeasurableSet.iUnion hB,?_⟩
        filter_upwards [ae_all_iff.2 hAB] with w hw
        apply propext
        change (w ∈ ⋃ n, A n) ↔ (w ∈ ⋃ n, B n)
        simp only [mem_iUnion]
        exact exists_congr fun n => Iff.of_eq (hw n) }
  refine ⟨H,?_,?_,?_,?_,?_⟩
  · intro a b hab A hA
    obtain ⟨B,hB,hAB⟩ := hA
    exact ⟨B,hG hab _ hB,hAB⟩
  · intro t A hA
    obtain ⟨B,hB,hAB⟩ := hA
    exact (show NullMeasurableSet A P from ⟨B,hGm t _ hB,hAB⟩).measurable_of_complete
  · intro t B hB
    refine ⟨Z t ⁻¹' B,hZ t hB,?_⟩
    filter_upwards [hZY t] with w hw
    change (Y t w ∈ B) = (Z t w ∈ B)
    rw [hw]
  · intro t
    exact ⟨R t,hR t,(hRS t).symm⟩
  · intro s t D hD B hB
    obtain ⟨D',hD',he⟩ := hD
    have h1 : (D ∩ S (s+t) ∩ {w | Y (s+t) w - Y s w ∈ B} : Set Omega) =ᵐ[P]
        (D' ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B} : Set Omega) := by
      filter_upwards [he,hRS (s+t),hZY (s+t),hZY s] with w h1 h2 h3 h4
      change ((w ∈ D ∧ w ∈ S (s+t)) ∧ Y (s+t) w - Y s w ∈ B) =
        ((w ∈ D' ∧ w ∈ R (s+t)) ∧ Z (s+t) w - Z s w ∈ B)
      rw [show (w ∈ D) = (w ∈ D') from h1, ← show (w ∈ R (s+t)) = (w ∈ S (s+t)) from h2,← h3,← h4]
    have h2 : (D ∩ S s : Set Omega) =ᵐ[P] (D' ∩ R s : Set Omega) := by
      filter_upwards [he,hRS s] with w h1 h2
      change (w ∈ D ∧ w ∈ S s) = (w ∈ D' ∧ w ∈ R s)
      rw [show (w ∈ D) = (w ∈ D') from h1,← show (w ∈ R s) = (w ∈ S s) from h2]
    have h3 : (S t ∩ Y t ⁻¹' B : Set Omega) =ᵐ[P] (R t ∩ Z t ⁻¹' B : Set Omega) := by
      filter_upwards [hRS t,hZY t] with w h1 h2
      change (w ∈ S t ∧ Y t w ∈ B) = (w ∈ R t ∧ Z t w ∈ B)
      rw [← show (w ∈ R t) = (w ∈ S t) from h1,← h2]
    rw [measure_congr h1,measure_congr h2,measure_congr h3]
    exact hReg s t D' hD' B hB
