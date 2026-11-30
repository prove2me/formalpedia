-- Prove2me | Theorems.hex_48.hex_ae.Thm_FD1D_V5_ContinuousProcess_map_spatialCount_spatialLawFromState
-- name    : FD1D.V5.ContinuousProcess.map_spatialCount_spatialLawFromState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:27:34.922696+00:00
-- url     : https://prove2.me/theorems/48ae1e63-596a-51ca-9654-ef1ef85dc87d
-- title:
--   Continuous Process: map spatial Count spatial Law From State
-- statement:
--   Fixed-state spatial counts follow the finite kernel from the matching point law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L378-L389
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L378-L389

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.map_spatialCount_spatialLawFromState
    (s₀ : SpatialState m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    Measure.map (spatialCount L)
        (spatialLawFromState (L := L) s₀ a fallback t) =
      ((Dynamics.kernel
        (L := L) (m := m) a ha hm).iterate t
          (FiniteLaw.dirac (spatialCount L s₀))).toMeasure := by sorry
