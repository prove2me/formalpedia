-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.excursionStoppedPathCoordinatesMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:46:16.072344+00:00
-- url     : https://prove2.me/submissions/ad96c617-1ed5-40be-8bb2-e4091061baf3

import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_d1.hex_39.Thm_Kyprianou_Ch06_Bridges_randomTimeEvaluationAEMeasurableV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Measurability of the lifetime and all stopped-path coordinates from
measurable inverse endpoints, including an infinite right endpoint. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (a b : Omega → WithTop NNReal) (ha : AEMeasurable a P) (hb : AEMeasurable b P) :
    let life : Omega → WithTop NNReal := fun w => if b w = ⊤ then ⊤ else
      (((b w).untopD 0 - (a w).untopD 0 : NNReal) : WithTop NNReal)
    let path := fun w r => if life w ≠ ⊤ ∧ (life w).untopD 0 ≤ r then
        runningMaximum X ((b w).untopD 0) w - runningMaximum X ((a w).untopD 0) w
      else X ((a w).untopD 0 + r) w - runningMaximum X ((a w).untopD 0) w
    Measurable life ∧ Measurable path := by
  classical
  dsimp only
  let A := fun w => (a w).untopD 0
  let B := fun w => (b w).untopD 0
  have hAm : AEMeasurable A P := (WithTop.measurable_untopD 0).comp_aemeasurable ha
  have hBm : AEMeasurable B P := (WithTop.measurable_untopD 0).comp_aemeasurable hb
  have hbm : Measurable b := aemeasurable_iff_measurable.mp hb
  let life : Omega → WithTop NNReal := fun w => if b w = ⊤ then ⊤ else
    ((B w - A w : NNReal) : WithTop NNReal)
  have hl : Measurable life := Measurable.ite (measurableSet_eq_fun hbm measurable_const)
    measurable_const (WithTop.measurable_coe.comp (aemeasurable_iff_measurable.mp (hBm.sub hAm)))
  have hma : AEMeasurable (fun w => runningMaximum X (A w) w) P :=
    Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX A hAm
  have hmb : AEMeasurable (fun w => runningMaximum X (B w) w) P :=
    Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX B hBm
  refine ⟨hl, ?_⟩
  apply measurable_pi_lambda
  intro r
  have hrc : ∀ᵐ w ∂P, ∀ t,
      ContinuousWithinAt (fun u => X u w) (Ici t) t :=
    hX.2.2.2.2.mono fun _ h t => (h t).1
  have he := Bridges.randomTimeEvaluationAEMeasurableV2 P X hX.1 hrc
    (fun w => A w + r) (hAm.add aemeasurable_const)
  have hs : MeasurableSet {w | life w ≠ ⊤ ∧ (life w).untopD 0 ≤ r} :=
    (measurableSet_eq_fun hl measurable_const).compl.inter
      (measurableSet_le (α := NNReal) ((WithTop.measurable_untopD 0).comp hl) measurable_const)
  exact Measurable.ite hs
    (aemeasurable_iff_measurable.mp (hmb.sub hma))
    (aemeasurable_iff_measurable.mp (he.sub hma))
