-- Prove2me | solution 1 for Kyprianou.Ch05.commonPoissonPairIndependentIncrementsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:42:20.846488+00:00
-- url     : https://prove2.me/submissions/52116d69-cc21-476c-9ed8-26cdcf647a91

import Mathlib
import Theorems.hex_87.hex_6c.Thm_ProbabilityTheory_iIndep_prmEvalSigma
import Theorems.hex_89.hex_42.Thm_Kyprianou_Ch05_pointFamilyRegionLintegralMeasurableV1
import Theorems.hex_f3.hex_23.Thm_Kyprianou_Ch05_positivePoissonPathIncrementStripV1WeightedV1
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {E Lambda : Type} [MeasurableSpace E] [Nonempty E] [MeasurableSpace Lambda]
    (q r : E → ℝ) (hq : Measurable q) (hr : Measurable r)
    (Q : Measure Lambda) [IsProbabilityMeasure Q] (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hiq : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (hir : Integrable (fun z : E => min (1 : ℝ) |r z|) Pi)
    (d e : ℝ) :
    let X := fun (t : NNReal) (w : Lambda) =>
      d * (t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y : E | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    let Y := fun (t : NNReal) (w : Lambda) =>
      e * (t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y : E | 0 < r y},
        ENNReal.ofReal (r z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ (n : ℕ) (t : Fin (n+1) → NNReal), Monotone t →
      iIndepFun (fun i : Fin n => fun w =>
        (X (t i.succ) w - X (t i.castSucc) w,
         Y (t i.succ) w - Y (t i.castSucc) w)) Q := by
  dsimp only
  intro n t ht
  let R (i : Fin n) := Ioc (t i.castSucc : ℝ) (t i.succ : ℝ) ×ˢ (univ : Set E)
  have hp : Pairwise (fun i j : Fin n => Disjoint (R i) (R j)) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro z hi hj
    rcases lt_or_gt_of_ne hij with h|h
    · have hh : (t i.succ : ℝ) ≤ (t j.castSucc : ℝ) := by
        exact_mod_cast ht (Fin.succ_le_castSucc_iff.mpr h)
      exact (not_lt_of_ge (hi.1.2.trans hh)) hj.1.1
    · have hh : (t j.succ : ℝ) ≤ (t i.castSucc : ℝ) := by
        exact_mod_cast ht (Fin.succ_le_castSucc_iff.mpr h)
      exact (not_lt_of_ge (hj.1.2.trans hh)) hi.1.1
  let H (p : E → ℝ) (c : ℝ) (i : Fin n) (w : Lambda) :=
    c*((t i.succ : ℝ)-(t i.castSucc : ℝ)) +
    (∫⁻ z in Ioc (t i.castSucc : ℝ) (t i.succ : ℝ) ×ˢ {y : E | 0 < p y},
      ENNReal.ofReal (p z.2) ∂(poissonRandomMeasure K Z w)).toReal
  have hm (p : E → ℝ) (h : Measurable p) (c : ℝ) (i : Fin n) :
      Measurable[prmEvalSigma K Z ((volume : Measure ℝ).prod Pi) (R i)] (H p c i) := by
    let S := Ioc (t i.castSucc : ℝ) (t i.succ : ℝ) ×ˢ {y : E | 0 < p y}
    have hs : S ⊆ R i := fun z hz => ⟨hz.1,mem_univ _⟩
    have hmeas := pointFamilyRegionLintegralMeasurableV1 ((volume : Measure ℝ).prod Pi)
      K Z S (measurableSet_Ioc.prod (measurableSet_lt measurable_const h))
      (fun z => ENNReal.ofReal (p z.2)) (ENNReal.measurable_ofReal.comp (h.comp measurable_snd))
    exact (ENNReal.measurable_toReal.comp (hmeas.mono (prmEvalSigma_mono hs) le_rfl)).const_add _
  let G (i : Fin n) (w : Lambda) := (H q d i w,H r e i w)
  have hi : iIndepFun G Q := by
    apply (iIndepFun_iff_iIndep (fun _ : Fin n => (inferInstance : MeasurableSpace (ℝ × ℝ))) _ Q).2
    refine iIndep_of_iIndep_of_le (ProbabilityTheory.iIndep_prmEvalSigma hd hp) ?_
    intro i
    exact ((hm q hq d i).prodMk (hm r hr e i)).comap_le
  apply hi.congr
  intro i
  filter_upwards [positivePoissonPathIncrementStripV1WeightedV1 q hq Q Pi K Z hd hiq d,
    positivePoissonPathIncrementStripV1WeightedV1 r hr Q Pi K Z hd hir e] with w hw hv
  exact Prod.ext (hw (t i.castSucc) (t i.succ) (ht (Fin.castSucc_le_succ i))).symm
    (hv (t i.castSucc) (t i.succ) (ht (Fin.castSucc_le_succ i))).symm
