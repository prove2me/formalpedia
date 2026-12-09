-- Prove2me | solution 1 for Noba2021.Bridges.upperReflectedDiscountOrder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:54:58.660761+00:00
-- url     : https://prove2.me/submissions/059ef628-f226-430d-b2cb-76f460985f10

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a9.hex_6d.Thm_Noba2021_Bridges_measurableReflectedExitFunctional
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 < q) :
    let R (l x : ℝ) := ∫ ω, disc q (firstBelow (upper M a x) l ω) ∂P
    (∀ l x, R l x ∈ Icc 0 1) ∧ (∀ l, Antitone (R l)) ∧ (∀ x, Monotone (fun l => R l x)) := by
  dsimp only
  let G (l x : ℝ) (ω : Ω) := disc q (firstBelow (upper M a x) l ω)
  let R (l x : ℝ) := ∫ ω, G l x ω ∂P
  obtain ⟨hd,hb,_⟩ := Noba2021.Bridges.discountedTwoExitOrder q hq.le
  let p (ω : Ω) (t : ℝ≥0) := M.X t ω
  have hp : Measurable p := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hI (l x : ℝ) : Integrable (G l x) P := by
    obtain ⟨K,hKm,hK⟩ := Noba2021.Bridges.measurableReflectedExitFunctional (max 0 (a-x)) (a-l)
      (le_max_left _ _)
    let W (ω : Ω) := disc q (K (p ω))
    have hW : Measurable W :=
      ((Noba2021.Bridges.discountContinuous q hq).measurable.comp hKm).comp hp
    have hEq : W =ᵐ[P] G l x := by
      filter_upwards [M.levy.cadlag_ae] with ω ho
      have h0 := congrFun M.levy.start_zero ω
      have ht (t : ℝ≥0) : 0 ≤ LevyExtrema.SBA.runSup (p ω) t :=
        ((Noba2021.Bridges.runningSupForCadlag (p ω) ho h0).2.1 t).2
      have hmax (t : ℝ≥0) : max (max 0 (a-x)) (LevyExtrema.SBA.runSup (p ω) t) =
          max (a-x) (LevyExtrema.SBA.runSup (p ω) t) :=
        le_antisymm (max_le (max_le ((ht t).trans (le_max_right _ _)) (le_max_left _ _))
          (le_max_right _ _)) (max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _))
      unfold W G
      rw [hK _ ho h0]
      congr 1
      unfold firstAbove firstBelow
      congr 1
      ext t
      constructor
      · rintro ⟨s,hs,h,rfl⟩
        refine ⟨s,hs,?_ ,rfl⟩
        change a-l < max (max 0 (a-x)) (LevyExtrema.SBA.runSup (p ω) s)-p ω s at h
        rw [hmax s] at h
        unfold upper Kyprianou.Ch03.reflectedSup
        change a-(max (a-x) (LevyExtrema.SBA.runSup (p ω) s)-p ω s) < l
        linarith
      · rintro ⟨s,hs,h,rfl⟩
        refine ⟨s,hs,?_ ,rfl⟩
        change a-l < max (max 0 (a-x)) (LevyExtrema.SBA.runSup (p ω) s)-p ω s
        rw [hmax s]
        unfold upper Kyprianou.Ch03.reflectedSup at h
        change a-(max (a-x) (LevyExtrema.SBA.runSup (p ω) s)-p ω s) < l at h
        linarith
    refine (Integrable.of_bound hW.aestronglyMeasurable 1 ?_).congr hEq
    exact Eventually.of_forall (fun ω => by
      let u : WithTop ℝ≥0 := K (p ω)
      change |disc q u| ≤ 1
      rw [abs_of_nonneg (hb u).1]
      exact (hb u).2)
  have hU (x y : ℝ) (hxy : x ≤ y) (t : ℝ≥0) (ω : Ω) :
      upper M a x t ω ≤ upper M a y t ω := by
    unfold upper Kyprianou.Ch03.reflectedSup
    have H := max_le_max (sub_le_sub_left hxy a)
      (show LevyExtrema.SBA.runSup (p ω) t ≤ LevyExtrema.SBA.runSup (p ω) t from le_rfl)
    change a-(max (a-x) (LevyExtrema.SBA.runSup (p ω) t)-p ω t) ≤
      a-(max (a-y) (LevyExtrema.SBA.runSup (p ω) t)-p ω t)
    linarith
  refine ⟨fun l x => ⟨integral_nonneg (fun _ => (hb _).1),?_⟩,?_,?_⟩
  · have H := integral_mono (hI l x) (integrable_const (1:ℝ)) (fun _ => (hb _).2)
    simpa only [integral_const,probReal_univ,one_smul] using H
  · intro l x y hxy
    exact integral_mono (hI l y) (hI l x) (fun ω => hd
      ((Noba2021.Bridges.strictPassageOrder (upper M a x) (upper M a y) ω l l le_rfl
        (fun t => hU x y hxy t ω)).2))
  · intro x l r hlr
    exact integral_mono (hI l x) (hI r x) (fun ω => hd
      ((Noba2021.Bridges.strictPassageOrder (upper M a x) (upper M a x) ω l r hlr
        (fun _ => le_rfl)).2))
