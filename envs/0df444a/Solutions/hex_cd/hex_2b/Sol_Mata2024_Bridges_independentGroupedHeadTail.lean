-- Prove2me | solution 1 for Mata2024.Bridges.independentGroupedHeadTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:46:07.888358+00:00
-- url     : https://prove2.me/submissions/663dc1b6-bbf8-4d89-bfad-477c54353f4b

import Theorems.hex_c0.hex_5b.Thm_Mata2024_Bridges_productMiddleSwap
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {Ω U V A B C D : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → U) (Y : Ω → V)
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (f : U → A) (g : U → B) (u : V → C) (v : V → D)
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v)
    (h₁ : IndepFun (f ∘ X) (g ∘ X) P) (h₂ : IndepFun (u ∘ Y) (v ∘ Y) P) :
    P.map (fun ω => ((f (X ω),u (Y ω)),(g (X ω),v (Y ω)))) =
      ((P.map (f ∘ X)).prod (P.map (u ∘ Y))).prod
        ((P.map (g ∘ X)).prod (P.map (v ∘ Y))) := by
  let a := P.map (f ∘ X)
  let b := P.map (g ∘ X)
  let c := P.map (u ∘ Y)
  let d := P.map (v ∘ Y)
  letI : IsProbabilityMeasure a := Measure.isProbabilityMeasure_map (hf.comp hX).aemeasurable
  letI : IsProbabilityMeasure b := Measure.isProbabilityMeasure_map (hg.comp hX).aemeasurable
  letI : IsProbabilityMeasure c := Measure.isProbabilityMeasure_map (hu.comp hY).aemeasurable
  letI : IsProbabilityMeasure d := Measure.isProbabilityMeasure_map (hv.comp hY).aemeasurable
  let Z (z : (A×B)×(C×D)) := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have hmZ : Measurable Z := by
    exact (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  let F (z : U) := (f z,g z)
  let G (z : V) := (u z,v z)
  have hmF : Measurable F := hf.prodMk hg
  have hmG : Measurable G := hu.prodMk hv
  have H := (hXY.comp hmF hmG).map_prod_eq_prod_map_map (hmF.comp hX).aemeasurable (hmG.comp hY).aemeasurable
  change P.map (fun ω => ((F ∘ X) ω,(G ∘ Y) ω)) = (P.map (F ∘ X)).prod (P.map (G ∘ Y)) at H
  have hA := h₁.map_prod_eq_prod_map_map (hf.comp hX).aemeasurable (hg.comp hX).aemeasurable
  have hC := h₂.map_prod_eq_prod_map_map (hu.comp hY).aemeasurable (hv.comp hY).aemeasurable
  change P.map (F ∘ X) = a.prod b at hA
  change P.map (G ∘ Y) = c.prod d at hC
  change P.map (Z ∘ (fun ω => ((F ∘ X) ω,(G ∘ Y) ω))) = _
  rw [← Measure.map_map hmZ ((hmF.comp hX).prodMk (hmG.comp hY)),H,hA,hC]
  exact Mata2024.Bridges.productMiddleSwap a b c d
