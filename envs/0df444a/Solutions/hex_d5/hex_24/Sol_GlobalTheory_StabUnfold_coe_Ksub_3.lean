-- Prove2me | solution 3 for GlobalTheory.StabUnfold.coe_Ksub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:20:21.608854+00:00
-- url     : https://prove2.me/submissions/d97a974d-37e7-43d9-880f-214359ac6d18

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.StabUnfold
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
variable {I : AutInst}
theorem solution (I : AutInst) : (Ksub I : Set I.Gf) = I.Kset := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold I.Gf; try unfold I.Kset; first | rfl | simp_all | ring | omega | grind | aesop)
