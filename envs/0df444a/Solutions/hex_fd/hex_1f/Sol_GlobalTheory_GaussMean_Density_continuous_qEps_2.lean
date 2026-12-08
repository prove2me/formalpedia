-- Prove2me | solution 2 for GlobalTheory.GaussMean.Density.continuous_qEps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:49.878871+00:00
-- url     : https://prove2.me/submissions/074471c1-f11e-47e6-89aa-a23f510b6942

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Density
theorem solution {n : ℕ} (ε : Fin n → Bool) : Continuous (qEps ε) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold qEps; first | fun_prop | continuity | measurability | simp_all | aesop)
