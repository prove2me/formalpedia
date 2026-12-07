-- Prove2me | Theorems.hex_46.hex_64.Thm_GlobalTheory_SBOrth_base
-- name    : GlobalTheory.SBOrth.base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:51.23404+00:00
-- url     : https://prove2.me/theorems/4664b440-838f-58ed-b524-8d8b539a898d
-- title:
--   SBOrth: base
-- statement:
--   The SBOrth construction uses the base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantCharactersSeparate.lean#L54-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantCharactersSeparate.lean#L54-L84

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_b7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantCharactersSeparate
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
open GlobalTheory GlobalTheory.SBOrth
open Set Function
variable {Z : Type} [TopologicalSpace Z]

theorem GlobalTheory.SBOrth.base (β : (Z → ℂ) → (Z → ℂ) → ℂ)
    (hsm : ∀ (a : ℂ), ∀ f ∈ SB Z, ∀ g ∈ SB Z, β (a • f) g = a * β f g ∧ β f (a • g) = starRingEnd ℂ a * β f g)
    (x y : Z) (χ : Z → ℂ) (hχlc : IsLocallyConstant χ) (hχn : ∀ z, ‖χ z‖ = 1) (hχne : χ x ≠ χ y)
    (hχβ : ∀ f ∈ SB Z, ∀ g ∈ SB Z, β (χ * f) (χ * g) = β f g) :
    PairNull β (χ ⁻¹' {χ x}) (χ ⁻¹' {χ y}) := by sorry
