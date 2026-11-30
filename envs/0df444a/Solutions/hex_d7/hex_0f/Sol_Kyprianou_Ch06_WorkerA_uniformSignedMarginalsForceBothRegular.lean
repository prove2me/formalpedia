-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.uniformSignedMarginalsForceBothRegular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:31:25.218121+00:00
-- url     : https://prove2.me/submissions/0ae90c03-1b86-491d-9674-9655f16f007c

import Theorems.hex_c0.hex_b1.Thm_Kyprianou_Ch06_WorkerA_irregularPositiveMarginalMassSmall
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Mathlib.Tactic.Linarith
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) (c : Real) (hc : 0 < c)
    (hmass : ∀ t : NNReal, 0 < t →
      c ≤ P.real {w | 0 < X t w} ∧ c ≤ P.real {w | X t w < 0}) :
    IsRegularFor P X 0 (Ioi 0) ∧ IsRegularFor P X 0 (Iio 0) := by
  have hp (Y : NNReal → Omega → Real) (hY : IsRealLevyProcess P Y)
      (hYmass : ∀ t : NNReal, 0 < t → c ≤ P.real {w | 0 < Y t w}) :
      IsRegularFor P Y 0 (Ioi 0) := by
    by_contra hn
    obtain ⟨d,hd,hsmall⟩ := WorkerA.irregularPositiveMarginalMassSmall P Y hY hn
      (c/2) (by positivity)
    obtain ⟨t,ht,htd⟩ := exists_between hd
    have h := (hYmass t ht).trans (hsmall t ht htd)
    linarith
  refine ⟨hp X hX (fun t ht => (hmass t ht).1),?_⟩
  let Y (t : NNReal) (w : Omega) := -X t w
  have hY := Kyprianou.Ch06.Bridges.negRealLevyProcessV2 P X hX
  have hy : IsRegularFor P Y 0 (Ioi 0) := hp Y hY (fun t ht => by
    simpa [Y,neg_pos] using (hmass t ht).2)
  have he (w : Omega) : firstEntranceTime Y 0 (Ioi 0) w =
      firstEntranceTime X 0 (Iio 0) w := by
    unfold firstEntranceTime
    congr 1
    ext x
    simp [Y,neg_pos]
  unfold IsRegularFor at hy ⊢
  simpa only [he] using hy
