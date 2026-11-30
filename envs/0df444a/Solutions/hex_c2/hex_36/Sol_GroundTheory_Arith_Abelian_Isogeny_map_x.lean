-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.map_x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:19:13.601259+00:00
-- url     : https://prove2.me/submissions/468f19c4-47f9-4fb8-9ddd-166c666c92ae

import Mathlib
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Theorems.hex_26.hex_f9.Thm_GroundTheory_Arith_Abelian_Isogeny_val_eq
import Theorems.hex_1a.hex_0b.Thm_GroundTheory_Global_isogBaseChange_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') : (φ.map σ).x = ffMap σ E φ.x := by
  let _ := σ.toAlgebra
  let _ := Classical.decEq F'
  show xOf _ (isogBaseChange (F' := F') φ).1 = _
  rw [isogBaseChange_val, φ.val_eq, Point.map_some]
  rfl
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
