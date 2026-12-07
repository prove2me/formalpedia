-- Prove2me | Theorems.hex_2f.hex_50.Thm_UpperTheory_mem_iSup_automorphicReps_of_invariant_form
-- name    : UpperTheory.mem_iSup_automorphicReps_of_invariant_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:34:35.868559+00:00
-- url     : https://prove2.me/theorems/2f502b7d-59f4-5069-bb51-5ebd1c86bbfc
-- title:
--   Upper Theory: mem i Sup automorphic Reps of invariant form
-- statement:
--   The Upper Theory construction uses the mem i Sup automorphic Reps of invariant form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/MemISupAutomorphicRepsOfInvariantForm.lean#L8-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/MemISupAutomorphicRepsOfInvariantForm.lean#L8-L48

import Mathlib
import Definitions.hex_01.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryAdmissibleFiniteMultiplicity
import Definitions.hex_48.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpanRangeEqTopOfIsIrreducible
import Definitions.hex_d8.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemISupIrreducibleOfAdmissibleUnitary
import Definitions.hex_e9.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdmissibleEquivariantFormsRepresentation
import Definitions.hex_97.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemISupAutomorphicRepsOfInvariantForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.DefU

theorem UpperTheory.mem_iSup_automorphicReps_of_invariant_form :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (B : (UA E n → ℂ) →ₗ⋆[ℂ] (UA E n → ℂ) →ₗ[ℂ] ℂ), (∀ φ, IsAutFormU φ → B φ φ = 0 → φ = 0) → (∀ x φ ψ, IsAutFormU φ → IsAutFormU ψ → B (RU E n x φ) (RU E n x ψ) = B φ ψ) → ∀ φ : UA E n → ℂ, IsAutFormU φ → φ ∈ ⨆ σ : {σ : Submodule ℂ (UA E n → ℂ) // IsAutRepU σ}, σ.1 := by sorry
