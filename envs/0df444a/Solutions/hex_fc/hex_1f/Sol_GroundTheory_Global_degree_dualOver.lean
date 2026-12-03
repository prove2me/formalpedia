-- Prove2me | solution 1 for GroundTheory.Global.degree_dualOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T01:12:58.532867+00:00
-- url     : https://prove2.me/submissions/0acda9cd-c66e-4829-b970-c5c30a70f4c8

import Mathlib
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Theorems.hex_78.hex_6d.Thm_GroundTheory_Global_isogBaseChange_dualOver
import Theorems.hex_1e.hex_16.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_dual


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
variable {F : Type u} [Field F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
  [E''.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') : (dualOver φ).degree = φ.degree := by
  classical
  rw [← degree_isogBaseChange (Ω := AlgebraicClosure F), isogBaseChange_dualOver,
    Isogeny.degree_dual, degree_isogBaseChange]
end GroundTheory.Global
