-- Prove2me | solution 1 for Kyprianou.Ch03.reflectionFutureSupProxyAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-24T21:38:08.101241+00:00
-- url     : https://prove2.me/submissions/e2898071-2196-43b9-8138-e9221d1f937b

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Definitions.hex_97.hex_ef.Def_Kyprianou_Ch03_ReflectedProcesses
import Theorems.hex_32.hex_44.Thm_Kyprianou_Ch03_reflectedSignedFutureSupVersionV1
open MeasureTheory ProbabilityTheory Filter Kyprianou.Ch03
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsLevyProcess X P)
    (r : Omega → NNReal) (c : ℝ) (t : NNReal) :
    ∃ K : (NNReal → ℝ) → ℝ, Measurable K ∧
      (∀ᵐ w ∂P,
        K (fun u => X u w) = LevyExtrema.SBA.runSup (fun u => c * X u w) t) ∧
      (∀ᵐ w ∂P,
        K (fun u => X (r w + u) w - X (r w) w) =
          LevyExtrema.SBA.runSup (fun u => c * (X (r w + u) w - X (r w) w)) t) := by
  exact reflectedSignedFutureSupVersionV1 P X hX c r t
