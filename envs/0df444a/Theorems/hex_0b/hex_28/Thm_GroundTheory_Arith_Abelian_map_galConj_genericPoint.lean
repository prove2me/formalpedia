-- Prove2me | Theorems.hex_0b.hex_28.Thm_GroundTheory_Arith_Abelian_map_galConj_genericPoint
-- name    : GroundTheory.Arith.Abelian.map_galConj_genericPoint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:40:38.185123+00:00
-- url     : https://prove2.me/theorems/0b289ade-e353-55c2-922c-02f5401ed517
-- title:
--   Abelian: map gal Conj generic Point
-- statement:
--   The Abelian construction uses the map gal Conj generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L217-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L217-L225

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_e2.hex_41.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TorsionGalois
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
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
omit [DecidableEq L]

theorem GroundTheory.Arith.Abelian.map_galConj_genericPoint (σ : L ≃ₐ[K] L)
    (ψ : (W₀.baseChange L).toAffine.FunctionField →ₐ[L] (W₀.baseChange L).toAffine.FunctionField) :
    Affine.Point.map (galConj W₀ σ ψ) (genericPoint (W₀.baseChange L)) =
      galFFPoint W₀ σ (Affine.Point.map ψ (genericPoint (W₀.baseChange L))) := by sorry
