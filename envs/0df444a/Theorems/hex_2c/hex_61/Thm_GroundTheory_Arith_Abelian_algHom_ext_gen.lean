-- Prove2me | Theorems.hex_2c.hex_61.Thm_GroundTheory_Arith_Abelian_algHom_ext_gen
-- name    : GroundTheory.Arith.Abelian.algHom_ext_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:20:38.683145+00:00
-- url     : https://prove2.me/theorems/2c61aa74-033c-45ac-bdf2-3a2fbe0d9713
-- title:
--   Abelian: alg Hom ext gen
-- statement:
--   The Abelian construction uses the alg Hom ext gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean#L42-L52

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
omit [DecidableEq F]

theorem GroundTheory.Arith.Abelian.algHom_ext_gen {L : Type*} [Field L] [Algebra F L]
    {ψ₁ ψ₂ : W.toAffine.FunctionField →ₐ[F] L} (hx : ψ₁ (genX W) = ψ₂ (genX W))
    (hy : ψ₁ (genY W) = ψ₂ (genY W)) : ψ₁ = ψ₂ := by sorry
