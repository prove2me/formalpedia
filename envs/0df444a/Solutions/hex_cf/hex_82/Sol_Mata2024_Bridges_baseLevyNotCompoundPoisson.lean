-- Prove2me | solution 1 for Mata2024.Bridges.baseLevyNotCompoundPoisson
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:16:32.263794+00:00
-- url     : https://prove2.me/submissions/131a8081-fa60-49c4-80c1-0d09cc2c2deb

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_50.hex_06.Thm_Mata2024_Bridges_compoundPoissonCharacteristicSmallTime
import Theorems.hex_e3.hex_22.Thm_Mata2024_Bridges_boundedCharacteristicExcludesBase
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M) :
    ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P M.X := by
  intro h
  obtain ⟨B,hB,H⟩ := Mata2024.Bridges.compoundPoissonCharacteristicSmallTime P M.X
    (fun t => (M.adapted t).mono (F.le t) le_rfl) h
  obtain ⟨hv,hd,hn⟩ := Mata2024.Bridges.boundedCharacteristicExcludesBase M B hB H
  exact hM.2.elim (fun h => h hv) (fun h => h.elim (fun h => h hd) hn)
