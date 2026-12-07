-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_centred_driver_full_law_is_independent_of_start
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:51:50.492341+00:00
-- url     : https://prove2.me/submissions/20353b78-9f30-4670-b769-9dede275c316

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (x y : ℝ) :
    (X.law x).map (fun w t => X.path 0 w - X.path t w) =
        (X.law y).map (fun w t => X.path 0 w - X.path t w) := by
  classical
  let Z (t : Time) (w : Ω) := X.path 0 w - X.path t w
  have hZ (t : Time) : Measurable (Z t) := (X.coordinate_measurable 0).sub (X.coordinate_measurable t)
  let f (S : Finset Time) (w : Ω) (t : S) := Z t.1 w
  have hf (S : Finset Time) : Measurable (f S) := measurable_pi_lambda _ fun t => hZ t.1
  have hl (z : ℝ) (s a : Time) (hs : s ≤ a) :
      (X.law z).map (fun w => X.path a w - X.path s w) =
        (X.law 0).map (X.path (a-s)) := by
    simpa only [add_tsub_cancel_of_le hs] using hX.2.1 z s (a-s)
  have he (z : ℝ) (S : Finset Time) (s a : Time) (hs : s ≤ a) (hS : ∀ t ∈ S, t ≤ s) :
      (X.law z).map (fun w => (f S w,X.path a w - X.path s w)) =
        ((X.law z).map (f S)).prod ((X.law 0).map (X.path (a-s))) := by
    let P := fun (w : Ω) (t : {t : Time // t ≤ s}) => X.path t.1 w
    have hcoord (t : Time) (ht : t ≤ s) :
        Measurable[MeasurableSpace.comap P inferInstance] (X.path t) := by
      exact Measurable.of_comap_le
        (MeasurableSpace.comap_le_comap_pi (g := fun (r : {t : Time // t ≤ s}) w => X.path r.1 w)
          (⟨t,ht⟩ : {t : Time // t ≤ s}))
    have hObs : Measurable[MeasurableSpace.comap P inferInstance] (f S) := by
      exact @measurable_pi_lambda Ω _ (fun _ => ℝ) (MeasurableSpace.comap P inferInstance) _
        (f S) fun t => (hcoord 0 zero_le).sub (hcoord t.1 (hS _ t.2))
    have hV : Measurable (fun w => X.path a w - X.path s w) :=
      (X.coordinate_measurable a).sub (X.coordinate_measurable s)
    have hInd : IndepFun (f S) (fun w => X.path a w - X.path s w) (X.law z) := by
      apply indep_of_indep_of_le_left _ (measurable_iff_comap_le.1 hObs)
      simpa only [add_tsub_cancel_of_le hs] using hX.2.2 z s (a-s)
    letI := X.probability z
    rw [hInd.map_prod_eq_prod_map_map (hf S).aemeasurable hV.aemeasurable,hl z s a hs]
  letI (z : ℝ) := X.probability z
  have hFin (S : Finset Time) : (X.law x).map (f S) = (X.law y).map (f S) := by
    refine Finset.induction_on_max S ?_ ?_
    · have hEmpty : f ∅ = fun _ => (0 : (∅ : Finset Time) → ℝ) := by
        funext w t
        exact False.elim (Finset.notMem_empty t.1 t.2)
      rw [hEmpty, Measure.map_const, Measure.map_const]
      simp
    · intro a S htop hrec
      by_cases hne : S.Nonempty
      · let s := S.max' hne
        have hs : s ∈ S := Finset.max'_mem S hne
        have hsa : s ≤ a := (htop s hs).le
        have hS (t : Time) (ht : t ∈ S) : t ≤ s := Finset.le_max' S t ht
        let dec (p : (S → ℝ) × ℝ) (t : (insert a S : Finset Time)) : ℝ :=
          if ht : t.1 ∈ S then p.1 ⟨t.1,ht⟩ else p.1 ⟨s,hs⟩ - p.2
        have hd : Measurable dec := by
          refine measurable_pi_lambda _ fun t => ?_
          by_cases ht : t.1 ∈ S
          · simp only [dec,dif_pos ht]
            exact (measurable_pi_apply _).comp measurable_fst
          · simp only [dec,dif_neg ht]
            exact ((measurable_pi_apply _).comp measurable_fst).sub measurable_snd
        have hStep (z : ℝ) :
            (X.law z).map (f (insert a S)) =
              (((X.law z).map (f S)).prod ((X.law 0).map (X.path (a-s)))).map dec := by
          rw [← he z S s a hsa hS]
          have hm : Measurable (fun w => (f S w,X.path a w - X.path s w)) :=
            (hf S).prodMk ((X.coordinate_measurable a).sub (X.coordinate_measurable s))
          rw [Measure.map_map hd hm]
          congr 1
          funext w t
          by_cases ht : t.1 ∈ S
          · simp [dec,ht,f]
          · have et : t.1 = a := (Finset.mem_insert.1 t.2).resolve_right ht
            have haS : a ∉ S := fun ha => (lt_irrefl a) (htop a ha)
            simp only [Function.comp_apply,dec,dif_neg ht,dif_neg haS,f,Z,et]
            ring
        rw [hStep x,hStep y,hrec]
      · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst S
        let dec (r : ℝ) (_ : (insert a (∅ : Finset Time) : Finset Time)) : ℝ := -r
        have hd : Measurable dec := measurable_pi_lambda _ fun _ => measurable_neg
        have hStep (z : ℝ) :
            (X.law z).map (f (insert a ∅)) = ((X.law 0).map (X.path a)).map dec := by
          have hp : (X.law 0).map (X.path a) =
              (X.law z).map (fun w => X.path a w - X.path 0 w) :=
            by simpa only [tsub_zero] using (hl z 0 a zero_le).symm
          have hm : Measurable (fun w => X.path a w - X.path 0 w) :=
            (X.coordinate_measurable a).sub (X.coordinate_measurable 0)
          rw [hp, Measure.map_map hd hm]
          congr 1
          funext w t
          have et : t.1 = a := by simpa using t.2
          simp [dec,f,Z,et,neg_sub]
        rw [hStep x,hStep y]
  have hFull : Measurable (fun w t => Z t w) := measurable_pi_lambda _ hZ
  have hx := ProbabilityTheory.isProjectiveLimit_map (X := Z) (P := X.law x) hFull.aemeasurable
  have hy := ProbabilityTheory.isProjectiveLimit_map (X := Z) (P := X.law y) hFull.aemeasurable
  change @MeasureTheory.IsProjectiveLimit Time (fun _ => ℝ) _ _ (fun S => (X.law x).map (f S)) at hx
  change @MeasureTheory.IsProjectiveLimit Time (fun _ => ℝ) _ _ (fun S => (X.law y).map (f S)) at hy
  simp_rw [hFin] at hx
  letI (S : Finset Time) : IsProbabilityMeasure ((X.law y).map (f S)) :=
    Measure.isProbabilityMeasure_map (hf S).aemeasurable
  exact hx.unique hy
