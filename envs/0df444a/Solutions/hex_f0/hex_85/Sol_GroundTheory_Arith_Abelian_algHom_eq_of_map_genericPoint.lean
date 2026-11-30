-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.algHom_eq_of_map_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:25:40.297586+00:00
-- url     : https://prove2.me/submissions/dd88510c-b8c5-4cbc-9fce-95820773b433

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_71.hex_a1.Thm_GroundTheory_Arith_Abelian_map_genericPoint_eq
import Theorems.hex_2c.hex_61.Thm_GroundTheory_Arith_Abelian_algHom_ext_gen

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
variable [W.IsElliptic]
omit [DecidableEq F]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution
    {ψ₁ ψ₂ : W.toAffine.FunctionField →ₐ[F] W.toAffine.FunctionField}
    (h : Point.map ψ₁ (genericPoint W) = Point.map ψ₂ (genericPoint W)) : ψ₁ = ψ₂ := by
  obtain ⟨h₁, e₁⟩ := map_genericPoint_eq W ψ₁
  obtain ⟨h₂, e₂⟩ := map_genericPoint_eq W ψ₂
  rw [e₁, e₂, Point.some.injEq] at h
  exact algHom_ext_gen W h.1 h.2
end GroundTheory.Arith.Abelian
