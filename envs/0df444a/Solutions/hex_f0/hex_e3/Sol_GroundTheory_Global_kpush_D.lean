-- Prove2me | solution 1 for GroundTheory.Global.kpush_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:38.985121+00:00
-- url     : https://prove2.me/submissions/a3557794-eb3c-4e93-962c-710b9b93cf34

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential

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
open WeierstrassCurve.Affine (Point equation_iff nonsingular_iff')
universe u v
variable {F : Type u} [Field F] {L L' : Type*} [Field L] [Algebra F L] [Field L'] [Algebra F L']
namespace GroundTheory.Global
theorem _root_.solution (σ : L →ₐ[F] L') (a : L) : kpush σ (D F L a) = D F L' (σ a) := by
  let _ : Algebra L L' := σ.toRingHom.toAlgebra
  have _ : IsScalarTower F L L' := IsScalarTower.of_algebraMap_eq fun a => (σ.commutes a).symm
  exact KaehlerDifferential.map_D F F L L' a
end GroundTheory.Global
