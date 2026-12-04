-- Prove2me | solution 1 for jointSurvivingPrefixLawFromTailRectanglesV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:59:58.29601+00:00
-- url     : https://prove2.me/submissions/376e629f-fa3b-4fcc-a0c5-71675331d362

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' Z E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Z] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (L : Ω → WithTop NNReal) (L' : Ω' → WithTop NNReal)
    (X : Ω → Z) (X' : Ω' → Z) (N : Ω → Measure E) (N' : Ω' → Measure E)
    (hL : Measurable L) (hL' : Measurable L') (hX : Measurable X) (hX' : Measurable X')
    (hN : Measurable N) (hN' : Measurable N') (s : NNReal)
    (hEq : ∀ t : NNReal, s ≤ t → ∀ A : Set Z, MeasurableSet A →
      ∀ B : Set (Measure E), MeasurableSet B →
      P {w | (t : WithTop NNReal) < L w ∧ X w ∈ A ∧ N w ∈ B} =
      Q {w | (t : WithTop NNReal) < L' w ∧ X' w ∈ A ∧ N' w ∈ B}) :
    Measure.map (fun w => ((L w,X w),N w)) (P.restrict {w | (s : WithTop NNReal) < L w}) =
      Measure.map (fun w => ((L' w,X' w),N' w)) (Q.restrict {w | (s : WithTop NNReal) < L' w}) := by
  let S : Set Ω := {w | (s : WithTop NNReal) < L w}
  let S' : Set Ω' := {w | (s : WithTop NNReal) < L' w}
  let Z' := WithTop NNReal × Z
  have hS : MeasurableSet S := measurableSet_lt measurable_const hL
  have hS' : MeasurableSet S' := measurableSet_lt measurable_const hL'
  apply Measure.ext_prod
  intro C B hC hB
  let P₀ := Measure.map (fun w => (L w,X w)) (P.restrict (N ⁻¹' B ∩ S))
  let Q₀ := Measure.map (fun w => (L' w,X' w)) (Q.restrict (N' ⁻¹' B ∩ S'))
  have hBase : P₀ = Q₀ := by
    apply Measure.ext_prod
    intro D A hD hA
    let V := X ⁻¹' A ∩ (N ⁻¹' B ∩ S)
    let V' := X' ⁻¹' A ∩ (N' ⁻¹' B ∩ S')
    let μ := Measure.map L (P.restrict V)
    let ν := Measure.map L' (Q.restrict V')
    have hm (T : Set (WithTop NNReal)) (hT : MeasurableSet T) :
        μ T = P (L ⁻¹' T ∩ V) := by
      rw [show μ = Measure.map L (P.restrict V) from rfl,
        Measure.map_apply hL hT,Measure.restrict_apply (hL hT)]
    have hn (T : Set (WithTop NNReal)) (hT : MeasurableSet T) :
        ν T = Q (L' ⁻¹' T ∩ V') := by
      rw [show ν = Measure.map L' (Q.restrict V') from rfl,
        Measure.map_apply hL' hT,Measure.restrict_apply (hL' hT)]
    have hWhole : μ Set.univ = ν Set.univ := by
      rw [hm _ MeasurableSet.univ,hn _ MeasurableSet.univ,preimage_univ,preimage_univ,
        Set.univ_inter,Set.univ_inter]
      have he : V = {w | (s : WithTop NNReal) < L w ∧ X w ∈ A ∧ N w ∈ B} := by
        ext w
        change (X w ∈ A ∧ N w ∈ B ∧ (s : WithTop NNReal) < L w) ↔ _
        simp only [Set.mem_ofPred_eq]
        tauto
      have he' : V' = {w | (s : WithTop NNReal) < L' w ∧ X' w ∈ A ∧ N' w ∈ B} := by
        ext w
        change (X' w ∈ A ∧ N' w ∈ B ∧ (s : WithTop NNReal) < L' w) ↔ _
        simp only [Set.mem_ofPred_eq]
        tauto
      rw [he,he']
      exact hEq s le_rfl A hA B hB
    have hTail (t : WithTop NNReal) : μ (Ioi t) = ν (Ioi t) := by
      by_cases ht : t = ⊤
      · simp [ht]
      obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp ht
      rw [hm _ measurableSet_Ioi,hn _ measurableSet_Ioi,← ha]
      have he : L ⁻¹' Ioi (a : WithTop NNReal) ∩ V =
          {w | ((max a s : NNReal) : WithTop NNReal) < L w ∧ X w ∈ A ∧ N w ∈ B} := by
        ext w
        change ((a : WithTop NNReal) < L w ∧ X w ∈ A ∧ N w ∈ B ∧ (s : WithTop NNReal) < L w) ↔ _
        rw [WithTop.coe_max]
        simp only [Set.mem_ofPred_eq]
        rw [max_lt_iff]
        tauto
      have he' : L' ⁻¹' Ioi (a : WithTop NNReal) ∩ V' =
          {w | ((max a s : NNReal) : WithTop NNReal) < L' w ∧ X' w ∈ A ∧ N' w ∈ B} := by
        ext w
        change ((a : WithTop NNReal) < L' w ∧ X' w ∈ A ∧ N' w ∈ B ∧ (s : WithTop NNReal) < L' w) ↔ _
        rw [WithTop.coe_max]
        simp only [Set.mem_ofPred_eq]
        rw [max_lt_iff]
        tauto
      rw [he,he']
      exact hEq _ (le_max_right _ _) A hA B hB
    have heq : μ = ν := by
      apply Measure.ext_of_Iic
      intro t
      rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),
        measure_compl measurableSet_Ioi (measure_ne_top _ _),hWhole,hTail]
    have htest := congrArg (fun m : Measure (WithTop NNReal) => m D) heq
    change μ D = ν D at htest
    rw [hm D hD,hn D hD] at htest
    change (Measure.map (fun w => (L w,X w)) (P.restrict (N ⁻¹' B ∩ S))) (D ×ˢ A) =
      (Measure.map (fun w => (L' w,X' w)) (Q.restrict (N' ⁻¹' B ∩ S'))) (D ×ˢ A)
    rw [Measure.map_apply (hL.prodMk hX) (hD.prod hA),Measure.map_apply (hL'.prodMk hX') (hD.prod hA),
      Measure.restrict_apply ((hL.prodMk hX) (hD.prod hA)),
      Measure.restrict_apply ((hL'.prodMk hX') (hD.prod hA))]
    change P ((L ⁻¹' D ∩ X ⁻¹' A) ∩ (N ⁻¹' B ∩ S)) =
      Q ((L' ⁻¹' D ∩ X' ⁻¹' A) ∩ (N' ⁻¹' B ∩ S'))
    rw [Set.inter_assoc,Set.inter_assoc]
    exact htest
  have htest := congrArg (fun m : Measure Z' => m C) hBase
  change (Measure.map (fun w => (L w,X w)) (P.restrict (N ⁻¹' B ∩ S))) C =
    (Measure.map (fun w => (L' w,X' w)) (Q.restrict (N' ⁻¹' B ∩ S'))) C at htest
  rw [Measure.map_apply (hL.prodMk hX) hC,Measure.map_apply (hL'.prodMk hX') hC,
    Measure.restrict_apply ((hL.prodMk hX) hC),Measure.restrict_apply ((hL'.prodMk hX') hC)] at htest
  change (Measure.map (fun w => ((L w,X w),N w)) (P.restrict S)) (C ×ˢ B) =
    (Measure.map (fun w => ((L' w,X' w),N' w)) (Q.restrict S')) (C ×ˢ B)
  rw [Measure.map_apply ((hL.prodMk hX).prodMk hN) (hC.prod hB),
    Measure.map_apply ((hL'.prodMk hX').prodMk hN') (hC.prod hB),
    Measure.restrict_apply (((hL.prodMk hX).prodMk hN) (hC.prod hB)),
    Measure.restrict_apply (((hL'.prodMk hX').prodMk hN') (hC.prod hB))]
  change P (((fun w => (L w,X w)) ⁻¹' C ∩ N ⁻¹' B) ∩ S) =
    Q (((fun w => (L' w,X' w)) ⁻¹' C ∩ N' ⁻¹' B) ∩ S')
  rw [Set.inter_assoc,Set.inter_assoc]
  exact htest
