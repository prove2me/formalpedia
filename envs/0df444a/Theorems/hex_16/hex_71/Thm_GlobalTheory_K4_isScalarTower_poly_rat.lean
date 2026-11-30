-- Prove2me | Theorems.hex_16.hex_71.Thm_GlobalTheory_K4_isScalarTower_poly_rat
-- name    : GlobalTheory.K4.isScalarTower_poly_rat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:04:10.076134+00:00
-- url     : https://prove2.me/theorems/167147d2-f2b2-5c8e-ab81-120c40be8114
-- title:
--   K4: is Scalar Tower poly rat
-- statement:
--   The K4 construction uses the is Scalar Tower poly rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HahnPowOrderLeadingCoeff.lean#L150-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HahnPowOrderLeadingCoeff.lean#L150-L151

import Mathlib
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Mdl
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Polynomial
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
attribute [local instance] algConst algPoly algRat algMdl

theorem GlobalTheory.K4.isScalarTower_poly_rat (X : Tower Ω ε) (Γ' : Subgroup SL(2, ℤ)) :
    IsScalarTower (Polynomial Ω) (RatFunc Ω) (lev X Γ') := by sorry
