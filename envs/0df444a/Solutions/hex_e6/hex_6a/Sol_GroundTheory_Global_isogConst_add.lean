-- Prove2me | solution 1 for GroundTheory.Global.isogConst_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:36:36.70758+00:00
-- url     : https://prove2.me/submissions/5b9432f5-69f3-4ee4-a137-0415d45377d4

import Mathlib
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Theorems.hex_be.hex_39.Thm_GroundTheory_Global_algebraMap_isogConst
import Theorems.hex_7a.hex_43.Thm_GroundTheory_Global_isogCoeff_add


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
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution {φ ψ χ : Isogeny E E'} (h : χ.1 = φ.1 + ψ.1) :
    isogConst χ = isogConst φ + isogConst ψ :=
  (algebraMap F E.toAffine.FunctionField).injective (by
    rw [map_add, algebraMap_isogConst, algebraMap_isogConst, algebraMap_isogConst, isogCoeff_add h])
end GroundTheory.Global
