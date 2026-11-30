-- Prove2me | solution 1 for PI.NRCW.sgLo_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:19:31.081935+00:00
-- url     : https://prove2.me/submissions/70d7adb3-5bd8-47c2-a5a8-075ff082666a

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_7f.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_IsLoUniConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open Formalism.MainNotions.S PI.PairValDefs Matrix
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K]
namespace PI.NRCW
theorem _root_.solution {N : ℕ} (U : Matrix (Fin N) (Fin N) K) : sgLo Uᴴ = star (sgUp U) := by
  unfold sgLo sgUp
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · exact Matrix.conjTranspose_apply _ _ _
  · rw [star_zero]
end PI.NRCW
