-- Prove2me | solution 1 for GroundTheory.Global.pointMap_eq_vcPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:24:20.420927+00:00
-- url     : https://prove2.me/submissions/f847f655-30e1-41ca-a363-27a9a466f906

import Mathlib
import Definitions.hex_c4.hex_fb.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphism
import Definitions.hex_7e.hex_a7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SupersingularPowField
import Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
import Theorems.hex_8d.hex_ad.Thm_GroundTheory_Global_vcPoint_constPoint
import Theorems.hex_0c.hex_36.Thm_GroundTheory_Arith_Abelian_map_translate_genericPoint
import Theorems.hex_85.hex_1b.Thm_GroundTheory_Global_IsShortForm_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {A B : WeierstrassCurve F}
  [A.IsElliptic] [B.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (C : VariableChange F) (hC : C • A = B) (ψ : Isogeny A B)
    (hψ : ψ.1 = vcPoint (C.baseChange A.toAffine.FunctionField)
      (Elliptic.baseChange_smul_eq C _ hC) (genericPoint A)) (R : A.toAffine.Point) :
    ψ.pointMap R = vcPoint C hC R := by
  apply Isogeny.pointMap_eq_of_map_translate
  rw [hψ, Elliptic.map_vcPoint C (translate A R) hC, map_translate_genericPoint, vcPoint_add,
    vcPoint_constPoint]
end GroundTheory.Global
