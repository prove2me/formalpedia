-- Prove2me | Theorems.hex_29.hex_4a.Thm_GlobalTheory_AV_AbVar_toEnd0_apply
-- name    : GlobalTheory.AV.AbVar.toEnd0_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:58:17.673625+00:00
-- url     : https://prove2.me/theorems/294ae81a-770b-5ade-b0f0-3900038eef7d
-- title:
--   Ab Var: to End0 apply
-- statement:
--   The Ab Var construction uses the to End0 apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EndIsogenyAlgebraInjectiveClearDenom.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EndIsogenyAlgebraInjectiveClearDenom.lean#L16-L17

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_fd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomTorsionFreeStatement
import Definitions.hex_b3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndIsogenyAlgebraInjectiveClearDenom
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.toEnd0_apply {K : Type} [Field K] (A : AbVar K) (f : End A) :
    toEnd0 A f = TensorProduct.mk ℤ ℚ (End A) 1 f := by sorry
