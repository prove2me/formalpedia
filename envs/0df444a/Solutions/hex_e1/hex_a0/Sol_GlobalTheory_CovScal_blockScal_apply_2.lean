-- Prove2me | solution 2 for GlobalTheory.CovScal.blockScal_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:39:58.749198+00:00
-- url     : https://prove2.me/submissions/6d594980-3516-4c23-bfb5-aa362baa706f

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_31.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZlatticeCovolumeEqOfCoprimeScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.CovScal
theorem solution {ι κ : Type} (d : ι → ℝ) (y : ι → κ → ℝ) :
    blockScal κ d y = fun v i => d v * y v i := by 
  rfl
