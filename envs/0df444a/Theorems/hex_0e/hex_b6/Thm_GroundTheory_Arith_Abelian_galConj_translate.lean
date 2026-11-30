-- Prove2me | Theorems.hex_0e.hex_b6.Thm_GroundTheory_Arith_Abelian_galConj_translate
-- name    : GroundTheory.Arith.Abelian.galConj_translate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:40:19.88486+00:00
-- url     : https://prove2.me/theorems/0eb6b50c-a715-507e-8ea7-97b4010dd2dc
-- title:
--   Abelian: gal Conj translate
-- statement:
--   The Abelian construction uses the gal Conj translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L228-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L228-L233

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
variable [IsAlgClosed L]

theorem GroundTheory.Arith.Abelian.galConj_translate (σ : L ≃ₐ[K] L) (R : (W₀.baseChange L).toAffine.Point) :
    galConj W₀ σ (translate (W₀.baseChange L) R) =
      translate (W₀.baseChange L) (galPointsHom K L W₀ σ R) := by sorry
