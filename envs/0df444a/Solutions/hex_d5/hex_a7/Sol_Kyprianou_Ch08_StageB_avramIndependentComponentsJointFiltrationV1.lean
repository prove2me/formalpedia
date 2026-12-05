-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.avramIndependentComponentsJointFiltrationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:42:53.101694+00:00
-- url     : https://prove2.me/submissions/e2285c12-3e88-4890-910b-e56717f6a1c5

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_46.hex_b5.Thm_Kyprianou_Ch08_StageB_independentOwnIncrementOfAllComponentPastsV1
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution
    {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ι → Filtration ℝ≥0 mΩ)
    (A : (i : ι) → AvramDividend.Classical.SpectrallyNegativeLevy P (F i))
    (hI : iIndepFun (fun i w t => (A i).X t w) P) :
    ∃ Fjoint : Filtration ℝ≥0 mΩ,
      ∃ B : ι → AvramDividend.Classical.SpectrallyNegativeLevy P Fjoint,
        ∀ i, (B i).X = (A i).X ∧ (B i).ν = (A i).ν ∧ (B i).c = (A i).c ∧ (B i).σ = (A i).σ := by
  let R := fun (i : ι) (w : Ω) (t : ℝ≥0) => (A i).X t w
  let M := fun i => MeasurableSpace.comap (R i) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))
  let G := fun (i : ι) (s : ℝ≥0) => ⨆ (t : ℝ≥0) (_ : t ≤ s),
    MeasurableSpace.comap ((A i).X t) (inferInstance : MeasurableSpace ℝ)
  have hSec (i : ι) (t : ℝ≥0) : Measurable ((A i).X t) :=
    ((A i).adapted t).mono ((F i).le t) le_rfl
  have hM : ∀ i, M i ≤ mΩ := fun i => (measurable_pi_lambda _ (hSec i)).comap_le
  have hSecM (i : ι) (t : ℝ≥0) : Measurable[M i] ((A i).X t) :=
    (measurable_pi_apply t).comp (Measurable.of_comap_le le_rfl : Measurable[M i] (R i))
  have hG (i : ι) (s : ℝ≥0) : G i s ≤ M i :=
    iSup₂_le fun t _ => (hSecM i t).comap_le
  have hGF (i : ι) (s : ℝ≥0) : G i s ≤ F i s :=
    iSup₂_le fun t hts => (((A i).adapted t).mono ((F i).mono hts) le_rfl).comap_le
  let H : Filtration ℝ≥0 mΩ := ⟨fun t => ⨆ i, G i t,
    (fun s t hst => iSup_le fun i =>
      (iSup₂_le fun u hu => le_iSup₂ (f := fun u _ => MeasurableSpace.comap ((A i).X u)
        (inferInstance : MeasurableSpace ℝ)) u (hu.trans hst)).trans
        (le_iSup (f := fun i => G i t) i)),
    (fun s => iSup_le fun i => (hG i s).trans (hM i))⟩
  have hAdapt (i : ι) : Adapted H (A i).X := by
    intro s
    apply Measurable.of_comap_le
    have hss : MeasurableSpace.comap ((A i).X s) (inferInstance : MeasurableSpace ℝ) ≤ G i s :=
      le_iSup₂ (f := fun u _ => MeasurableSpace.comap ((A i).X u)
        (inferInstance : MeasurableSpace ℝ)) s le_rfl
    exact hss.trans (le_iSup (f := fun i => G i s) i)
  have hIncr (i : ι) (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun w => (A i).X t w - (A i).X s w)
        (inferInstance : MeasurableSpace ℝ)) (H s) P :=
    independentOwnIncrementOfAllComponentPastsV1 P i M (fun j => G j s) _
      hM (fun j => hG j s) ((hSecM i t).sub (hSecM i s)).comap_le hI
      (indep_of_indep_of_le_right ((A i).indepIncrements s t hst) (hGF i s))
  let B : ι → AvramDividend.Classical.SpectrallyNegativeLevy P H := fun i =>
    { (A i) with adapted := hAdapt i, indepIncrements := hIncr i }
  exact ⟨H,B,fun i => ⟨rfl,rfl,rfl,rfl⟩⟩
