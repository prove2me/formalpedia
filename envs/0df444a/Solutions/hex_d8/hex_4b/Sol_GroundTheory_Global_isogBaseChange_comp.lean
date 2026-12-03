-- Prove2me | solution 1 for GroundTheory.Global.isogBaseChange_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T00:51:10.581235+00:00
-- url     : https://prove2.me/submissions/2e62488c-a636-4959-a21b-ee4a1df1241e

import Mathlib
import Definitions.hex_89.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentField
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Theorems.hex_3d.hex_cd.Thm_GroundTheory_Global_y_isogBaseChange
import Theorems.hex_90.hex_8f.Thm_GroundTheory_Arith_Abelian_Isogeny_comp_alt
import Theorems.hex_e9.hex_81.Thm_GroundTheory_Arith_Abelian_Isogeny_comp_y
import Theorems.hex_e4.hex_7a.Thm_GroundTheory_Arith_Abelian_Isogeny_ext_xy
import Theorems.hex_2e.hex_61.Thm_GroundTheory_Global_comap_isogBaseChange_bcEmb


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
open Polynomial GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
  {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (ψ : Isogeny E' E'') (φ : Isogeny E E') :
    isogBaseChange (F' := Ω) (ψ.comp φ) =
      (isogBaseChange (F' := Ω) ψ).comp (isogBaseChange (F' := Ω) φ) := by
  apply Isogeny.ext_xy
  · rw [x_isogBaseChange, Isogeny.comp_alt, Isogeny.comp_alt, x_isogBaseChange,
      comap_isogBaseChange_bcEmb]
  · rw [y_isogBaseChange, Isogeny.comp_y, Isogeny.comp_y, y_isogBaseChange,
      comap_isogBaseChange_bcEmb]
end GroundTheory.Global
