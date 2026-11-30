-- Prove2me | solution 1 for GlobalTheory.GaussMean.Density.measurableSet_qEps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:51:30.961864+00:00
-- url     : https://prove2.me/submissions/a79886d5-1c26-471c-b273-8668b8386488

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Theorems.hex_fd.hex_1f.Thm_GlobalTheory_GaussMean_Density_continuous_qEps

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
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (t : ℝ) :
    MeasurableSet {y : Fin n → ℂ | qEps ε y ≤ t} :=
  measurableSet_le (continuous_qEps ε).measurable measurable_const
end GlobalTheory.GaussMean.Density
