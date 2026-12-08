-- Prove2me | solution 3 for GlobalTheory.HodgeCoh.algTrace_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:34:34.541548+00:00
-- url     : https://prove2.me/submissions/edc8adb4-a496-43d8-82f7-38f233c11e0b

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable (B B' : Type*) [CommRing B] [CommRing B'] [Algebra B B'] [Module.Finite B B']
  [Module.Projective B B']
variable {B B'}
theorem solution (b : B') : algTrace B B' b = projTrace B B' (LinearMap.mul B B' b) := by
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
  | (try unfold algTrace; try unfold projTrace; try unfold LinearMap.mul; first | rfl | simp_all | ring | omega | grind | aesop)
