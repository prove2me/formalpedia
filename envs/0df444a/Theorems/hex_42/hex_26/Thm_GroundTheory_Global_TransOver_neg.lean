-- Prove2me | Theorems.hex_42.hex_26.Thm_GroundTheory_Global_TransOver_neg
-- name    : GroundTheory.Global.TransOver.neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:43:04.207808+00:00
-- url     : https://prove2.me/theorems/4226d0eb-aa3f-5dd2-9ed3-59fdae57b85d
-- title:
--   Trans Over: neg
-- statement:
--   The Trans Over construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/RespectsAddUniversal.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/RespectsAddUniversal.lean#L115-L119

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_2f.hex_b6.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian IntermediateField
universe u
variable {F : Type u} [Field F]
variable (E : WeierstrassCurve F) {L M : Type*} [Field L] [Algebra F L] [Field M]
  [Algebra F M] [Algebra L M] [IsScalarTower F L M] [DecidableEq L] [DecidableEq M]
variable {E}

theorem GroundTheory.Global.TransOver.neg {B : (E.baseChange M).toAffine.Point} (hB : TransOver E L B) :
    TransOver E L (-B) := by sorry
