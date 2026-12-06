-- Prove2me | Theorems.hex_16.hex_0d.Thm_GlobalTheory_SelfDualFirstProjAny_exists_pair_of_annihilator_any
-- name    : GlobalTheory.SelfDualFirstProjAny.exists_pair_of_annihilator_any
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:35:39.664234+00:00
-- url     : https://prove2.me/theorems/160d8958-8ae9-5cbe-a12b-48712f9eebff
-- title:
--   Self Dual First Proj Any: exists pair of annihilator any
-- statement:
--   The Self Dual First Proj Any construction uses the exists pair of annihilator any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeInvariantVector.lean#L18-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeInvariantVector.lean#L18-L103

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_b0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalSubgroupFirstProjEqAnnihilator
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_5b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeInvariantVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
open GlobalTheory GlobalTheory.SelfDualFirstProjAny

theorem GlobalTheory.SelfDualFirstProjAny.exists_pair_of_annihilator_any : ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (κ : Type) [Fintype κ] (ψ : AddChar (Fv F v) ℂ), Continuous ψ → (∀ t, ‖ψ t‖ = 1) → ψ ≠ 1 →
    ∀ (Λ : AddSubgroup ((κ → Fv F v) × (κ → Fv F v))) (c : Fv F v), c ≠ 0 →
    (∀ w, w ∈ Λ ↔ ∀ l ∈ Λ, ψ (w.1 ⬝ᵥ l.2 - l.1 ⬝ᵥ w.2) = 1) →
    (∀ l ∈ Λ, ∀ i, c * l.1 i ∈ v.adicCompletionIntegers F ∧ c * l.2 i ∈ v.adicCompletionIntegers F) →
    ∀ η : κ → Fv F v, (∀ b : κ → Fv F v, ((0 : κ → Fv F v), b) ∈ Λ → ψ (η ⬝ᵥ b) = 1) → ∃ y, (η, y) ∈ Λ := by sorry
