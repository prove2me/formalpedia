-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceCompletedNaturalGOUFiltrationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:20:08.882944+00:00
-- url     : https://prove2.me/submissions/2ead49a4-0cad-4765-ba97-f312e0fcef07

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P) :
    ∃ F : Filtration ℝ≥0 m, HasCompletedNaturalFiltration P D F ∧
      IsGOURightContinuousFiltration F ∧
      (∀ t (A : Set Ω), P A = 0 → MeasurableSet[F t] A) ∧
      ∀ u t, u ≤ t → Measurable[F t] (D.X u) := by
  have hz (w : Ω) : D.X 0 w = 0 := congrFun D.levy.start_zero w
  have hX (t : ℝ≥0) : Measurable (D.X t) := by
    have h := (D.levy.stationary_increments 0 t).aemeasurable_fst
    rw [zero_add] at h
    change AEMeasurable (fun w => D.X t w - D.X 0 w) P at h
    exact (by simpa only [hz, sub_zero] using h : AEMeasurable (D.X t) P).nullMeasurable.measurable_of_complete
  let N : Set (Set Ω) := {A | ∃ B : Set Ω, MeasurableSet B ∧ P B = 0 ∧ A ⊆ B}
  have hN : MeasurableSpace.generateFrom N ≤ m := by
    apply MeasurableSpace.generateFrom_le
    intro A hA
    obtain ⟨B, _, hB, hAB⟩ := hA
    exact measurableSet_of_null (measure_mono_null hAB hB)
  have hNat (t : ℝ≥0) : PerfCorrMSQ.natFiltr D.X t ≤ m := by
    unfold PerfCorrMSQ.natFiltr
    exact iSup₂_le (fun u _ => measurable_iff_comap_le.mp (hX u))
  let F : Filtration ℝ≥0 m :=
    { seq := fun t => PerfCorrMSQ.natFiltr D.X t ⊔ MeasurableSpace.generateFrom N
      mono' := by
        intro s t hst
        apply sup_le_sup _ le_rfl
        unfold PerfCorrMSQ.natFiltr
        exact iSup₂_le fun u hus => le_iSup_of_le u (le_iSup_of_le (hus.trans hst) le_rfl)
      le' := fun t => sup_le (hNat t) hN }
  have hF : HasCompletedNaturalFiltration P D F := fun _ => rfl
  haveI : F.IsRightContinuous :=
    Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P D.X D.levy F hF
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro t A
    constructor
    · exact fun h s hs => (F.mono hs.le) A h
    · intro hs
      apply Filtration.IsRightContinuous.measurableSet (𝓕 := F)
      rw [Filtration.rightCont_eq]
      exact MeasurableSpace.measurableSet_iInf.mpr fun s =>
        MeasurableSpace.measurableSet_iInf.mpr (hs s)
  · intro t A hA
    have hMeas : MeasurableSet[MeasurableSpace.generateFrom N] A :=
      MeasurableSpace.measurableSet_generateFrom ⟨A, measurableSet_of_null hA, hA, Subset.rfl⟩
    have hle : MeasurableSpace.generateFrom N ≤ F t := le_sup_right
    exact hle A hMeas
  · intro u t hut
    apply measurable_iff_comap_le.mpr
    apply le_trans _ (show PerfCorrMSQ.natFiltr D.X t ≤ F t from le_sup_left)
    unfold PerfCorrMSQ.natFiltr
    exact le_iSup_of_le u (le_iSup_of_le hut le_rfl)
