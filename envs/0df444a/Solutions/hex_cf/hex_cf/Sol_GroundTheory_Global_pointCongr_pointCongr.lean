-- Prove2me | solution 1 for GroundTheory.Global.pointCongr_pointCongr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:29:13.686775+00:00
-- url     : https://prove2.me/submissions/3b4e52cd-046c-4c1f-85cf-5545440e3140

import Mathlib
import Definitions.hex_14.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionMap
import Definitions.hex_ae.hex_11.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionLift
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval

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
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
namespace GroundTheory.Global
theorem _root_.solution {F : Type*} [Field F] [DecidableEq F]
    {V₁ V₂ V₃ : WeierstrassCurve F} (h₁ : V₁ = V₂) (h₂ : V₂ = V₃) (P : V₁.toAffine.Point) :
    pointCongr h₂ (pointCongr h₁ P) = pointCongr (h₁.trans h₂) P := by
  subst h₁; subst h₂; rfl
end GroundTheory.Global
