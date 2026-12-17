-- Prove2me | Theorems.hex_0a.hex_e0.Thm_GlobalTheory_AV_AbVar_isLocalizedModule_ratTensor
-- name    : GlobalTheory.AV.AbVar.isLocalizedModule_ratTensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:56:39.616437+00:00
-- url     : https://prove2.me/theorems/0ae01cde-6932-516c-b300-ec346e9c9f16
-- title:
--   Ab Var: is Localized Module rat Tensor
-- statement:
--   The Ab Var construction uses the is Localized Module rat Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EndIsogenyAlgebraInjectiveClearDenom.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EndIsogenyAlgebraInjectiveClearDenom.lean#L12-L14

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

theorem GlobalTheory.AV.AbVar.isLocalizedModule_ratTensor (M : Type) [AddCommGroup M] :
    IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1) := by sorry
