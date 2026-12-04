-- Prove2me | Theorems.hex_1d.hex_ae.Thm_GlobalTheory_LagrInvForm_proportional
-- name    : GlobalTheory.LagrInvForm.proportional
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:03:11.688068+00:00
-- url     : https://prove2.me/theorems/1dae2892-77fb-58f6-992f-6d52ccb93f8b
-- title:
--   Lagr Inv Form: proportional
-- statement:
--   The Lagr Inv Form construction uses the proportional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianInvariantFormsProportionalFinitePlace.lean#L188-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianInvariantFormsProportionalFinitePlace.lean#L188-L337

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_64.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatLinearFunctional
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFormsProportionalFinitePlace
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.LagrInvForm
open MeasureTheory

theorem GlobalTheory.LagrInvForm.proportional (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Invertible (2 : k)] (ψ : AddChar k ℂ) (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    (κ : Type) [Fintype κ] (Λ : Submodule k ((κ → k) × (κ → k)))
    (hiso : ∀ a ∈ Λ, ∀ b ∈ Λ, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) (hdim : Module.finrank k Λ = Fintype.card κ)
    (l₁ l₂ : ((κ → k) → ℂ) →ₗ[ℂ] ℂ)
    (h₁ : ∀ w ∈ Λ, ∀ φ ∈ SB (κ → k), l₁ (schr ψ w φ) = l₁ φ)
    (h₂ : ∀ w ∈ Λ, ∀ φ ∈ SB (κ → k), l₂ (schr ψ w φ) = l₂ φ)
    (hne : ∃ φ ∈ SB (κ → k), l₂ φ ≠ 0) : ∃ c : ℂ, ∀ φ ∈ SB (κ → k), l₁ φ = c * l₂ φ := by sorry
