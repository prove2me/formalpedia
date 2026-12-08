-- Prove2me | solution 3 for GlobalTheory.SecondOrbits.orderOf_iotaH
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:46:40.415712+00:00
-- url     : https://prove2.me/submissions/6ed2a7aa-db6c-4eb2-9bb7-4b6f7c9be736

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeOfLiesOver
import Definitions.hex_7a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlacesOffFirstOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
open GlobalTheory GlobalTheory.SecondOrbits
open NumberField GlobalTheory.InertCompare
theorem solution (φ : Formalism.HC.Frame) (t : φ.A) : orderOf (φ.iota t) = addOrderOf t := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold orderOf; try unfold iota; try unfold addOrderOf; first | rfl | ring | abel | norm_num | simp_all | grind)
