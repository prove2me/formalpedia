-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.galFF_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:58:49.223448+00:00
-- url     : https://prove2.me/submissions/c8252c50-5b91-4b11-b610-3b1521442b87

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_e2.hex_41.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TorsionGalois
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Theorems.hex_82.hex_08.Thm_GroundTheory_Arith_Abelian_galConj_apply
import Theorems.hex_0e.hex_b6.Thm_GroundTheory_Arith_Abelian_galConj_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WithZero
open scoped Polynomial.Bivariate
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] (W₀ : WeierstrassCurve K)
variable [DecidableEq L] [W₀.IsElliptic]
variable [IsAlgClosed L]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (σ : L ≃ₐ[K] L) (R : (W₀.baseChange L).toAffine.Point)
    (f : (W₀.baseChange L).toAffine.FunctionField) :
    galFF W₀ σ (translate (W₀.baseChange L) R f) =
      translate (W₀.baseChange L) (galPointsHom K L W₀ σ R) (galFF W₀ σ f) := by
  rw [← galConj_translate, galConj_apply, RingEquiv.symm_apply_apply]
end GroundTheory.Arith.Abelian
