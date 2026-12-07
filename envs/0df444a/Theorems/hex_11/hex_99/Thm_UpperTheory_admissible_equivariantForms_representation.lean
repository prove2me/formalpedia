-- Prove2me | Theorems.hex_11.hex_99.Thm_UpperTheory_admissible_equivariantForms_representation
-- name    : UpperTheory.admissible_equivariantForms_representation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:32:51.850979+00:00
-- url     : https://prove2.me/theorems/11997e01-7b86-53b2-843a-40fc5d540159
-- title:
--   Upper Theory: admissible equivariant Forms representation
-- statement:
--   The Upper Theory construction uses the admissible equivariant Forms representation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/AdmissibleEquivariantFormsRepresentation.lean#L37-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/AdmissibleEquivariantFormsRepresentation.lean#L37-L104

import Mathlib
import Definitions.hex_6a.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsIsOpenIsCompactSubgroupFiniteAdelicUnitary
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteDimensionalAutomorphicFormsUnitaryOfTypeLe
import Definitions.hex_72.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialOfNeBot
import Definitions.hex_d8.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemISupIrreducibleOfAdmissibleUnitary
import Definitions.hex_bb.hex_9d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AutTranslate
import Definitions.hex_e9.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdmissibleEquivariantFormsRepresentation
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.DefU

theorem UpperTheory.admissible_equivariantForms_representation :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (B : (UA E n → ℂ) →ₗ⋆[ℂ] (UA E n → ℂ) →ₗ[ℂ] ℂ), (∀ φ, IsAutFormU φ → B φ φ = 0 → φ = 0) → (∀ x φ ψ, IsAutFormU φ → IsAutFormU ψ → B (RU E n x φ) (RU E n x ψ) = B φ ψ) → ∀ (S : Type) [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S] (ρ : Representation ℂ (infU E n) S), Submodule.span ℂ (Set.range ρ) = ⊤ → ∀ f : S →ₗ[ℂ] (UA E n → ℂ), (∀ v, IsAutFormU (f v)) → (∀ (x : infU E n) v, f (ρ x v) = RU E n x (f v)) → ∀ v, f v ∈ ⨆ σ : {σ : Submodule ℂ (UA E n → ℂ) // IsAutRepU σ}, σ.1 := by sorry
