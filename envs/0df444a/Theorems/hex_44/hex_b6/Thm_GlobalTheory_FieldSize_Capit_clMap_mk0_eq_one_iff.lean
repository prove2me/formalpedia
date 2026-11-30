-- Prove2me | Theorems.hex_44.hex_b6.Thm_GlobalTheory_FieldSize_Capit_clMap_mk0_eq_one_iff
-- name    : GlobalTheory.FieldSize.Capit.clMap_mk0_eq_one_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:12:21.855527+00:00
-- url     : https://prove2.me/theorems/44b61b58-b281-5553-b7de-6263c30ddf7a
-- title:
--   Capit: cl Map mk0 eq one iff
-- statement:
--   The Capit construction uses the cl Map mk0 eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFieldIdealsPrincipal.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFieldIdealsPrincipal.lean#L20-L27

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
import Definitions.hex_64.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmoduleEqSpanOfPowEqSpanPow
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFieldIdealsPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.Capit

theorem GlobalTheory.FieldSize.Capit.clMap_mk0_eq_one_iff {A B : Type} [CommRing A] [IsDedekindDomain A] [CommRing B]
    [IsDedekindDomain B] (ψ : A →+* B) (hψ : Function.Injective ψ) (I : (Ideal A)⁰) :
    clMap ψ hψ (ClassGroup.mk0 I) = 1 ↔ (I.1.map ψ).IsPrincipal := by sorry
