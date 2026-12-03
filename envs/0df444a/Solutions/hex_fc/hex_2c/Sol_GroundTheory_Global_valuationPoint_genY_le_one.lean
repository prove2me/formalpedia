-- Prove2me | solution 1 for GroundTheory.Global.valuationPoint_genY_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T01:12:58.319436+00:00
-- url     : https://prove2.me/submissions/466b8c3c-44c7-4daf-9b82-48aea6f1a187

import Mathlib
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_17.hex_24.Def_GroundTheory_GlobalFields_ComplexMultiplication_VariableChangePoints
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Definitions.hex_7a.hex_1c.Def_GroundTheory_GlobalFields_ComplexMultiplication_IsogenyDegreeOne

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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {W : WeierstrassCurve F}
  [W.IsElliptic]
omit [DecidableEq F]
namespace GroundTheory.Global
theorem _root_.solution {P : W.toAffine.Point} (hP : P ≠ 0) :
    valuationPoint W P (genY W) ≤ 1 := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    show (heightOneOfNonsingular h).valuation _ (algebraMap _ _ _) ≤ 1
    exact HeightOneSpectrum.valuation_le_one _ _
end GroundTheory.Global
