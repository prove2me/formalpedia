-- Prove2me | solution 2 for GlobalTheory.LatDom.continuous_detNorm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:34:03.97481+00:00
-- url     : https://prove2.me/submissions/2635eb41-5d39-4a4f-9d8b-72b1e5ab1bca

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
theorem solution :
    Continuous fun x : InfinitePlace E → Fin j → Fin j → ℂ => detNorm E j x := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold InfinitePlace; try unfold detNorm; first | fun_prop | continuity | measurability | simp_all | aesop)
