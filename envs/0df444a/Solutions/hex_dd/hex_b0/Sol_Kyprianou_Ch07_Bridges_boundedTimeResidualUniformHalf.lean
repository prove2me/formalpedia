-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.boundedTimeResidualUniformHalf
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:00:23.378036+00:00
-- url     : https://prove2.me/submissions/833f0eec-4973-43b9-9c49-39b66dbb069d

import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_44.hex_50.Thm_Kyprianou_Ch05_levyCompactRangeTightV1
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (h : NNReal) :
    ∃ K : Real, 0≤K ∧ ∀ s t : NNReal, s≤t → t-s≤h →
      (1/2:ENNReal)≤P {w | |X t w-X s w|≤K} := by
  obtain ⟨Y,hY,hm,he⟩ := Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1 P X hX
  obtain ⟨K,B,hK,hBm,hB,hPath⟩ :=
    Kyprianou.Ch05.levyCompactRangeTightV1 P Y hY h (1/2:ENNReal) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro s t hst hgap
  let V : Set Real := {x | |x|≤K}
  have hV : MeasurableSet V := measurableSet_le measurable_id.abs measurable_const
  have hL := hX.2.2.1 s (t-s)
  rw [add_tsub_cancel_of_le hst] at hL
  have hm' : Measurable (fun w => X t w-X s w) := (hX.1 t).sub (hX.1 s)
  have hEq : P {w | |X t w-X s w|≤K}=P {w | |X (t-s) w|≤K} := by
    change P ((fun w => X t w-X s w) ⁻¹' V) = P (X (t-s) ⁻¹' V)
    rw [← Measure.map_apply hm' hV,hL,Measure.map_apply (hX.1 (t-s)) hV]
  rw [hEq]
  have hhalf : (1/2:ENNReal)≤P Bᶜ := by
    rw [measure_compl hBm (measure_ne_top _ _),measure_univ]
    calc
      (1/2:ENNReal) = 1-(1/2:ENNReal) := by norm_num
      _ ≤ 1-P B := tsub_le_tsub_left hB.le _
  apply hhalf.trans
  apply measure_mono_ae
  filter_upwards [he,hPath] with w hw hp
  intro hnot
  change |X (t-s) w|≤K
  rw [← hw]
  exact hp hnot _ ⟨bot_le,hgap⟩
