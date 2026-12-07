-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.residual_exponential_after_stopped_joint_product
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:23:51.246902+00:00
-- url     : https://prove2.me/submissions/7f77b010-fe5e-49da-aa85-721ad971925e

import Theorems.hex_98.hex_23.Thm_Kyprianou_Ch10_LampertiRepair_residual_exponential_product_after_path_clock
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω S V : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace V]
    (R : Measure Ω) [IsFiniteMeasure R] (Q : Measure V) [IsProbabilityMeasure Q]
    (E : Measure Mass) [IsProbabilityMeasure E] (q : Time)
    (hE : Killing.HasExponentialKilling E id q)
    (H : Ω → S) (W : Ω → V) (kill : Ω → Mass) (a : S → Time)
    (hH : Measurable H) (hW : Measurable W) (hk : Measurable kill) (ha : Measurable a)
    (hLaw : R.map (fun w => ((H w,W w),kill w)) = ((R.map H).prod Q).prod E) :
    (R.restrict {w | (a (H w) : Mass) < kill w}).map
      (fun w => ((H w,W w),kill w - (a (H w) : Mass))) =
      (((R.map H).withDensity (fun z => ENNReal.ofReal (Real.exp (-((q : ℝ)*(a z : ℝ)))))).prod Q).prod E := by
  let G := fun w => ((H w,W w),kill w)
  let A := fun z : S × V => a z.1
  let B := {z : (S × V) × Mass | (A z.1 : Mass) < z.2}
  let F (z : (S × V) × Mass) := (z.1,z.2 - (A z.1 : Mass))
  let density (z : S) := ENNReal.ofReal (Real.exp (-((q : ℝ)*(a z : ℝ))))
  have hd : Measurable density := by unfold density; fun_prop
  have hG : Measurable G := (hH.prodMk hW).prodMk hk
  have hA : Measurable A := ha.comp measurable_fst
  have haB : Measurable (fun z : (S × V) × Mass => (A z.1 : Mass)) :=
    ENNReal.continuous_coe.measurable.comp (hA.comp measurable_fst)
  have hB : MeasurableSet B := measurableSet_lt haB measurable_snd
  have hF : Measurable F := measurable_fst.prodMk (measurable_snd.sub haB)
  letI : IsFiniteMeasure (R.map H) := Measure.isFiniteMeasure_map R _
  let M := (R.map H).prod Q
  haveI : IsFiniteMeasure M := inferInstanceAs (IsFiniteMeasure ((R.map H).prod Q))
  have hMem := Kyprianou.Ch10.LampertiRepair.residual_exponential_product_after_path_clock M E q hE A hA
  change ((M.prod E).restrict B).map F =
    (M.withDensity (fun z => density z.1)).prod E at hMem
  change (R.restrict (G ⁻¹' B)).map (F ∘ G) =
    (((R.map H).withDensity density).prod Q).prod E
  rw [← Measure.map_map hF hG, ← Measure.restrict_map hG hB,
    show R.map G = M.prod E from hLaw, hMem]
  exact congrArg (fun P : Measure (S × V) => P.prod E)
    (prod_withDensity_left (μ := R.map H) (ν := Q) hd).symm
