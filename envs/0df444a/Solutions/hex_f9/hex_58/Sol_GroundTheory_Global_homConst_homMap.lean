-- Prove2me | solution 1 for GroundTheory.Global.homConst_homMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:37.487515+00:00
-- url     : https://prove2.me/submissions/58efdb4e-c0b7-40f4-ab43-956a5205305d

import Mathlib
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
import Definitions.hex_9c.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Endomorphisms
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Theorems.hex_c4.hex_00.Thm_GroundTheory_Global_homConst_toHom
import Theorems.hex_24.hex_46.Thm_GroundTheory_Global_invConst_map
import Theorems.hex_06.hex_04.Thm_GroundTheory_Arith_Abelian_isogOfHom_toHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point)
noncomputable section
open GroundTheory GroundTheory.Global
universe u
variable {F F' : Type u} [Field F] [Field F'] [IsAlgClosed F] [IsAlgClosed F'] [DecidableEq F]
  [DecidableEq F'] (σ : F →+* F') {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
  [E''.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (Q : isogHom E E') :
    homConst (E.map σ) (E'.map σ) (homMap σ Q) = σ (homConst E E' Q) := by
  by_cases hQ : Q = 0
  · rw [hQ, map_zero, map_zero, map_zero, map_zero]
  · rw [← isogOfHom_toHom Q hQ, homMap_toHom, homConst_toHom, homConst_toHom, invConst_map]
end GroundTheory.Global
