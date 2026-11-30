-- Prove2me | solution 1 for GroundTheory.Global.fieldRange_comap_frobeniusIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:46:17.637139+00:00
-- url     : https://prove2.me/submissions/6babc4eb-974e-4b88-9f8e-117b92e9855d

import Mathlib
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_7e.hex_a7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SupersingularPowField
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
import Theorems.hex_23.hex_33.Thm_GroundTheory_Global_comap_frobeniusIsogeny_genX
import Theorems.hex_fe.hex_a8.Thm_GroundTheory_Global_comap_frobeniusIsogeny_genY
import Theorems.hex_42.hex_64.Thm_GroundTheory_Arith_Abelian_adjoin_genX_genY
import Theorems.hex_a8.hex_39.Thm_GroundTheory_Arith_Abelian_map_top_eq_fieldRange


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
    (frobeniusIsogeny E p).comap.fieldRange = powField E p := by
  rw [← map_top_eq_fieldRange, ← adjoin_genX_genY (frobeniusTwist E p), adjoin_map, powField]
  congr 1
  rw [Set.image_insert_eq, Set.image_singleton, comap_frobeniusIsogeny_genX,
    comap_frobeniusIsogeny_genY]
end GroundTheory.Global
