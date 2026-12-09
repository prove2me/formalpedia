-- Prove2me | solution 1 for Noba2021.Bridges.independentLevySumCoordinateLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:23:45.88914+00:00
-- url     : https://prove2.me/submissions/eaf1cef4-2324-4433-abaf-0458e9fbdbcf

import Theorems.hex_de.hex_46.Thm_Kyprianou_Ch01_independentLevyProductSum
import Theorems.hex_a9.hex_e6.Thm_Noba2021_Bridges_levyWholeCoordinateLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω Λ Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Λ) (R : Measure Ξ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Λ → ℝ) (J : ℝ≥0 → Ξ → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q) (hJ : IsLevyProcess J R)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t)) (hJm : ∀ t, Measurable (J t))
    (h : ∀ t ξ, charFun (P.map (X t)) ξ=charFun (Q.map (Y t)) ξ*charFun (R.map (J t)) ξ) :
    P.map (fun ω t => X t ω) =
      (Q.prod R).map (fun p : Λ × Ξ => fun t => Y t p.1+J t p.2) := by
  let Z (t : ℝ≥0) (p : Λ × Ξ) := Y t p.1+J t p.2
  have hZ : IsLevyProcess Z (Q.prod R) :=
    Kyprianou.Ch01.independentLevyProductSum Q R Y J hY hJ hYm hJm
  have hZm (t : ℝ≥0) : Measurable (Z t) := ((hYm t).comp measurable_fst).add ((hJm t).comp measurable_snd)
  apply Noba2021.Bridges.levyWholeCoordinateLaw P (Q.prod R) X Z hX hZ hXm hZm
  intro t
  let A (p : ℝ × ℝ) := p.1+p.2
  let W (p : Λ × Ξ) := (Y t p.1,J t p.2)
  have hAm : Measurable A := measurable_fst.add measurable_snd
  have hWm : Measurable W := ((hYm t).comp measurable_fst).prodMk ((hJm t).comp measurable_snd)
  have hLaw : (Q.prod R).map (Z t) = (Q.map (Y t))∗(R.map (J t)) := by
    change (Q.prod R).map (A ∘ W) = _
    rw [← Measure.map_map hAm hWm]
    have hW : (Q.prod R).map W = (Q.map (Y t)).prod (R.map (J t)) :=
      (Measure.map_prod_map Q R (hYm t) (hJm t)).symm
    rw [hW]
    rfl
  letI : IsProbabilityMeasure (Q.map (Y t)) := Measure.isProbabilityMeasure_map (hYm t).aemeasurable
  letI : IsProbabilityMeasure (R.map (J t)) := Measure.isProbabilityMeasure_map (hJm t).aemeasurable
  apply Measure.ext_of_charFun
  funext ξ
  rw [hLaw,charFun_conv,h t ξ]
