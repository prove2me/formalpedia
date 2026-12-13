-- Prove2me | solution 2 for GroundTheory.Global.Elliptic.torusEquivPoint_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:41:06.850831+00:00
-- url     : https://prove2.me/submissions/90249c89-c50b-4aa7-9828-03fcd3479e1c

import Mathlib
import Definitions.hex_7b.hex_fa.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticFunctions
import Definitions.hex_1d.hex_92.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticRational
import Definitions.hex_e3.hex_d2.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticDegree
import Definitions.hex_db.hex_99.Def_GroundTheory_GlobalFields_ComplexMultiplication_Uniformization
import Definitions.hex_5f.hex_08.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationAddition
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology Set
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
open WeierstrassCurve.Affine
variable {L : PeriodPair}
theorem solution (z : ℂ) : torusEquivPoint L (Torus.mk L z) = toPoint L z := by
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
  | (try unfold torusEquivPoint; try unfold Torus.mk; try unfold toPoint; first | rfl | ring | abel | norm_num | simp_all | grind)
