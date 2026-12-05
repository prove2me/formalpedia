-- Prove2me | Theorems.hex_33.hex_6f.Thm_Kyprianou_Ch08_StageB_noStoppedComponentJumpLandingOnZeroV1
-- name    : Kyprianou.Ch08.StageB.noStoppedComponentJumpLandingOnZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:54:55.133889+00:00
-- url     : https://prove2.me/theorems/336f6a31-a121-5c0f-85af-cfce6415aa27
-- title:
--   No Stopped Component Jump Landing On Zero
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_41.hex_c9.Thm_Kyprianou_Ch08_StageB_actualMarkedClockSectionMeasurableV1
import Theorems.hex_d2.hex_f1.Thm_Kyprianou_Ch08_StageB_actualMarkedClockPredictableSetCompensationV1
import Theorems.hex_26.hex_db.Thm_Kyprianou_Ch08_StageB_originalReserveAndGenuineLeftLimitMeasurable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.noStoppedComponentJumpLandingOnZeroV1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (X : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    [SFinite X.ν] (L : ℝ≥0 × Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (hL : Measurable[F.rightCont.predictable] L)
    (hτ : MeasurableSet[F.rightCont.predictable]
      {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2})
    (hDiag : (∫⁻ t, ∫⁻ w,
      if (t : WithTop ℝ≥0) ≤ τ w then X.ν {z : ℝ | L (t,w)+z=0} else 0 ∂P ∂positiveTimeLebesgue) = 0) :
    let Z := fun t w => X.X t w - Function.leftLim (fun u => X.X u w) t
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) ≤ τ w → Z t w ≠ 0 → L (t,w)+Z t w ≠ 0 := by sorry
