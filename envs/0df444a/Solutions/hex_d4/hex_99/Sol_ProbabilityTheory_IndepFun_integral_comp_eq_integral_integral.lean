-- Prove2me | solution 1 for ProbabilityTheory.IndepFun.integral_comp_eq_integral_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:20:02.971161+00:00
-- url     : https://prove2.me/submissions/e55c2c33-f17c-44b7-8175-164edd4a5c62

import Mathlib

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

theorem IndepFun.integral_comp_eq_integral_integral {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} {Y : Ω → F} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    {g : E × F → ℝ} (hg : Measurable g) (hint : Integrable (fun ω => g (X ω, Y ω)) P) :
    Integrable (fun ω => ∫ ω', g (X ω, Y ω') ∂P) P ∧
      ∫ ω, g (X ω, Y ω) ∂P = ∫ ω, (∫ ω', g (X ω, Y ω') ∂P) ∂P := by
  have hmap : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
  have hXYm : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
  have hgint : Integrable g ((P.map X).prod (P.map Y)) := by
    rw [← hmap]
    exact (integrable_map_measure hg.aestronglyMeasurable hXYm.aemeasurable).mpr hint
  have hinner : ∀ x, ∫ y, g (x, y) ∂(P.map Y) = ∫ ω', g (x, Y ω') ∂P := by
    intro x
    exact integral_map hY.aemeasurable
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hsm : StronglyMeasurable (fun x => ∫ y, g (x, y) ∂(P.map Y)) :=
    hg.stronglyMeasurable.integral_prod_right'
  have hI := hgint.integral_prod_left
  constructor
  · have h2 := (integrable_map_measure hsm.aestronglyMeasurable hX.aemeasurable).mp hI
    simpa [Function.comp_def, hinner] using h2
  · calc ∫ ω, g (X ω, Y ω) ∂P = ∫ z, g z ∂(P.map (fun ω => (X ω, Y ω))) :=
          (integral_map hXYm.aemeasurable hg.aestronglyMeasurable).symm
      _ = ∫ x, ∫ y, g (x, y) ∂(P.map Y) ∂(P.map X) := by rw [hmap, integral_prod _ hgint]
      _ = ∫ ω, ∫ y, g (X ω, y) ∂(P.map Y) ∂P := integral_map hX.aemeasurable hsm.aestronglyMeasurable
      _ = ∫ ω, (∫ ω', g (X ω, Y ω') ∂P) ∂P := by simp_rw [hinner]

end ProbabilityTheory

open MeasureTheory ProbabilityTheory

theorem solution {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} {Y : Ω → F} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    {g : E × F → ℝ} (hg : Measurable g) (hint : Integrable (fun ω => g (X ω, Y ω)) P) :
    Integrable (fun ω => ∫ ω', g (X ω, Y ω') ∂P) P ∧
      ∫ ω, g (X ω, Y ω) ∂P = ∫ ω, (∫ ω', g (X ω, Y ω') ∂P) ∂P :=
  IndepFun.integral_comp_eq_integral_integral hX hY hXY hg hint
