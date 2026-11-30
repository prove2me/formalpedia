-- Prove2me | solution 1 for GlobalTheory.GaussMean.Density.continuous_qEps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:45:21.48061+00:00
-- url     : https://prove2.me/submissions/dc1bf901-b404-4edb-91a5-fcf1d276ee69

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
namespace GlobalTheory.GaussMean.Density
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) : Continuous (qEps ε) := by
  unfold qEps; fun_prop
end GlobalTheory.GaussMean.Density
