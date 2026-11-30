-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.app_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:35:46.18882+00:00
-- url     : https://prove2.me/submissions/a62dc993-65e4-4ceb-bf53-beb5dec52690

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny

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
theorem _root_.solution (ψ : Isogeny E' E'') (φ : Isogeny E E') {L : Type*} [Field L] [Algebra F L]
    [DecidableEq L] (P : (E.baseChange L).toAffine.Point) (hP : IsGenPt E P) :
    (ψ.comp φ).app P hP = ψ.app (φ.app P hP) (φ.isGenPt_app P hP) := by
  show Point.map _ (ψ.app φ.1 φ.isGenPt) = _
  rw [map_app]
  rfl
end GroundTheory.Arith.Abelian.Isogeny
