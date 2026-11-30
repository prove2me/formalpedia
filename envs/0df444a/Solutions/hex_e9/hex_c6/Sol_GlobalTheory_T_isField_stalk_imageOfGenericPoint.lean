-- Prove2me | solution 1 for GlobalTheory.T.isField_stalk_imageOfGenericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T18:23:40.529036+00:00
-- url     : https://prove2.me/submissions/54778c55-6742-454e-8db8-4a1251a061a5

import Mathlib
import Definitions.hex_e9.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldStalkImageOfGenericPoint
import Mathlib
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_12.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIdeal
import Definitions.hex_59.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamIdeal
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldStalkImageOfGenericPointStatement
import Theorems.hex_36.hex_0f.Thm_GlobalTheory_NormSheafDescent_isField_stalk_genPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Y Z : Scheme.{0}) (π : Y ⟶ Z) [IsIntegral Y] [GlobalTheory.IsNormalScheme Z], IsOpen (Set.range π) →
    IsField (Z.presheaf.stalk (GlobalTheory.NormSheafDescent.genPt π)) := by
  first | exact @GlobalTheory.NormSheafDescent.isField_stalk_genPt | exact GlobalTheory.NormSheafDescent.isField_stalk_genPt | (intros; apply GlobalTheory.NormSheafDescent.isField_stalk_genPt <;> assumption)
end _root_.GlobalTheory.T
