-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.comap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:37:36.445363+00:00
-- url     : https://prove2.me/submissions/2d8c8e12-dc6b-4310-b897-a3b19cf74a31

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Theorems.hex_a6.hex_14.Thm_P2M_GroundTheory_Arith_Abelian_algHom_eq_of_map_genericPoint__d74ac6c6f0e7
import Theorems.hex_7e.hex_f5.Thm_GroundTheory_Arith_Abelian_Isogeny_comp_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F]
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (ψ : Isogeny E' E'') (φ : Isogeny E E') :
    (ψ.comp φ).comap = φ.comap.comp ψ.comap := by
  apply algHom_eq_of_map_genericPoint' E''
  rw [map_comap_genericPoint, ← Point.map_map, map_comap_genericPoint, comp_val]
end GroundTheory.Arith.Abelian.Isogeny
