-- Prove2me | Theorems.hex_17.hex_71.Thm_GlobalTheory_DoubledSpace_finrank_glue
-- name    : GlobalTheory.DoubledSpace.finrank_glue
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T13:25:01.747158+00:00
-- url     : https://prove2.me/theorems/1771fb41-71f6-4940-8164-b7aac53107e7
-- title:
--   Doubled Space: finrank glue
-- statement:
--   The Doubled Space construction uses the finrank glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledIsotropicStructureGeneral.lean#L369-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledIsotropicStructureGeneral.lean#L369-L377

import Mathlib
import Definitions.hex_87.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianPairingAlgebra
import Definitions.hex_45.hex_51.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemIffForallMemLocalizeRingOfIntegers
import Definitions.hex_14.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_DifferentiableToContinuousLinearMap
import Definitions.hex_42.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledIsotropicStructureGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Module
open GlobalTheory.DoubledSpace
variable {E W : Type*} [Field E] [AddCommGroup W] [Module E W] {σ : E →+* E}
variable {h : W →ₗ[E] W →ₛₗ[σ] E} {X X' : Submodule E W}
variable [FiniteDimensional E W] (hσ : Function.Involutive σ) (hh : ∀ x y, σ (h x y) = h y x)
  (hn : ∀ x, (∀ y, h x y = 0) → x = 0)
include hσ hh hn

theorem GlobalTheory.DoubledSpace.finrank_glue (hX : ∀ x ∈ X, ∀ x' ∈ X, h x x' = 0) (hX' : ∀ x ∈ X', ∀ x' ∈ X', h x x' = 0)
    (φ : Reduced h X ≃ₗ[E] Reduced h X') : finrank E (glue h X X' φ) = finrank E W := by sorry
