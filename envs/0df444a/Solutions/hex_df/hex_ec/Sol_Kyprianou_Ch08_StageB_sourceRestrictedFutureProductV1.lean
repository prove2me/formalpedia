-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceRestrictedFutureProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:48:22.999729+00:00
-- url     : https://prove2.me/submissions/5506e252-ed84-46c1-bb8a-bc6c6199d88d

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω I E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 mΩ) (hF : HasCompletedNaturalFiltration P D F) :
    (∀ u t, u ≤ t → Measurable[F t] (D.X u)) ∧
    ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[F t] A →
    ∀ (G : Ω → E), Measurable[F t] G →
    ∀ (c : I → ℝ≥0),
      let Y := fun w i => D.X (t + c i) w - D.X t w
      let Z := fun w i => D.X (c i) w
      Measure.map (fun w => (G w, Y w)) (P.restrict A) =
        (Measure.map G (P.restrict A)).prod (Measure.map Z P) := by
  have hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P D.X F := hF
  have hPast (u t : ℝ≥0) (hut : u ≤ t) : Measurable[F t] (D.X u) := by
    apply measurable_iff_comap_le.mpr
    rw [hNatural t]
    apply le_trans _ le_sup_left
    unfold PerfCorrMSQ.natFiltr
    exact le_iSup_of_le u (le_iSup_of_le hut le_rfl)
  refine ⟨hPast, ?_⟩
  intro t A hA G hG c
  let Y := fun w i => D.X (t + c i) w - D.X t w
  let Z := fun w i => D.X (c i) w
  let Yfull := fun w u => D.X (t+u) w - D.X t w
  let Zfull := fun w u => D.X u w
  let project : (ℝ≥0 → ℝ) → (I → ℝ) := fun f i => f (c i)
  have hmX (u : ℝ≥0) : Measurable (D.X u) := (hPast u u le_rfl).mono (F.le u) le_rfl
  have hmG : Measurable G := hG.mono (F.le t) le_rfl
  have hmYf : Measurable Yfull := measurable_pi_lambda _ fun u => (hmX _).sub (hmX _)
  have hmZf : Measurable Zfull := measurable_pi_lambda _ hmX
  have hPr : Measurable project := measurable_pi_lambda _ fun i => measurable_pi_apply (c i)
  have hmY : Measurable Y := hPr.comp hmYf
  have hmZ : Measurable Z := hPr.comp hmZf
  change Measure.map (fun w => (G w, Y w)) (P.restrict A) =
    (Measure.map G (P.restrict A)).prod (Measure.map Z P)
  refine (Measure.prod_eq (fun B C hB hC => ?_)).symm
  let S := A ∩ G ⁻¹' B
  have hS : MeasurableSet[F t] S := hA.inter (hG hB)
  have h := Kyprianou.Ch03.strongMarkovDeterministicRestrictedPathV1 P F D.X
    D.levy hNatural t S hS
  have hval := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ (project ⁻¹' C)) h
  have hpC : MeasurableSet (project ⁻¹' C) := hPr hC
  change (Measure.map Yfull (P.restrict S)) (project ⁻¹' C) =
    (P S • Measure.map Zfull P) (project ⁻¹' C) at hval
  rw [Measure.map_apply hmYf hpC, Measure.smul_apply, Measure.map_apply hmZf hpC] at hval
  change (P.restrict S) (Y ⁻¹' C) = P S * P (Z ⁻¹' C) at hval
  rw [Measure.restrict_apply (hmY hC)] at hval
  rw [Measure.map_apply (hmG.prodMk hmY) (hB.prod hC),
    Measure.map_apply hmG hB, Measure.map_apply hmZ hC,
    Measure.restrict_apply ((hmG.prodMk hmY) (hB.prod hC)),
    Measure.restrict_apply (hmG hB)]
  have hLeft : ((fun w => (G w, Y w)) ⁻¹' (B ×ˢ C)) ∩ A = (Y ⁻¹' C) ∩ S := by
    ext w
    change ((G w ∈ B ∧ Y w ∈ C) ∧ w ∈ A) ↔
      (Y w ∈ C ∧ w ∈ A ∧ G w ∈ B)
    tauto
  rw [hLeft, show G ⁻¹' B ∩ A = S from inter_comm _ _]
  exact hval
