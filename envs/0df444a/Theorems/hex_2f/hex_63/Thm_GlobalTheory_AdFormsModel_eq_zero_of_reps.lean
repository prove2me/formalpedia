-- Prove2me | Theorems.hex_2f.hex_63.Thm_GlobalTheory_AdFormsModel_eq_zero_of_reps
-- name    : GlobalTheory.AdFormsModel.eq_zero_of_reps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:27:56.018209+00:00
-- url     : https://prove2.me/theorems/2f63090e-a110-5b46-a826-da6488ee1b8e
-- title:
--   Ad Forms Model: eq zero of reps
-- statement:
--   The Ad Forms Model construction uses the eq zero of reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFormsHilbertModuleExists.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFormsHilbertModuleExists.lean#L15-L21

import Mathlib
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistedLevelValues
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftModelsOn
import Definitions.hex_cc.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFormsHilbertModuleExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR Formalism.IndefR.Links
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.AdFormsModel
variable {G Γ W : Type} [Group G] [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ι : Γ →* G} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ} {I : Type} {y : I → G}

theorem GlobalTheory.AdFormsModel.eq_zero_of_reps (hy : Bridge.IsReps ι J y) {F : G → W} (hF : F ∈ Bridge.AdForms ι ρ J χ)
    (h0 : ∀ i, F (y i) = 0) : F = 0 := by sorry
