-- Prove2me | solution 1 for GroundTheory.Global.bcDiff_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:52:25.065417+00:00
-- url     : https://prove2.me/submissions/0dbb9da6-7f56-43da-b9ca-fcc6db4fa0ad

import Mathlib
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange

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
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F']
variable (E : WeierstrassCurve F) [E.IsElliptic]
omit [E.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (a : E.toAffine.FunctionField) (η : Ω[E.toAffine.FunctionField⁄F]) :
    bcDiff (F' := F') E (a • η) = bcEmb (F' := F') E a • bcDiff E η := by
  let _ : Algebra E.toAffine.FunctionField (E.baseChange F').toAffine.FunctionField :=
    (bcEmb (F' := F') E).toRingHom.toAlgebra
  have _ : IsScalarTower F E.toAffine.FunctionField (E.baseChange F').toAffine.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun a => ((bcEmb (F' := F') E).commutes a).symm
  show KaehlerDifferential.map F F' _ _ (a • η) = _
  rw [LinearMap.map_smul]
  exact (algebraMap_smul (E.baseChange F').toAffine.FunctionField a _).symm
end GroundTheory.Global
