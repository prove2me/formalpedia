-- Prove2me | solution 1 for GroundTheory.Global.comap_frobeniusIsogeny_genY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:26:53.894844+00:00
-- url     : https://prove2.me/submissions/1c2ae104-77f3-464f-b442-5e2dcba21b44

import Mathlib
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_7e.hex_a7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SupersingularPowField
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
import Theorems.hex_54.hex_06.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_genY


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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime]
  [CharP F p]
namespace GroundTheory.Global
theorem _root_.solution :
    (frobeniusIsogeny E p).comap (genY (frobeniusTwist E p)) = genY E ^ p :=
  (frobeniusIsogeny E p).comap_genY
end GroundTheory.Global
