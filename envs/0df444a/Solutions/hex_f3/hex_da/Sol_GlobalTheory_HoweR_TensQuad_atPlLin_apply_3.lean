-- Prove2me | solution 3 for GlobalTheory.HoweR.TensQuad.atPlLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:31:33.278508+00:00
-- url     : https://prove2.me/submissions/0fe7d807-720f-4fc1-adb9-fc3477bfdcc6

import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_55.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlActionQuadraticRelationModuloPiTensorAtFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.TensQuad
variable {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
theorem solution (w : T) (L : Module.End ℂ (V w)) : atPlLin w L = atPl w L := by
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
  | (try unfold atPlLin; try unfold atPl; first | rfl | simp_all | ring | omega | grind | aesop)
