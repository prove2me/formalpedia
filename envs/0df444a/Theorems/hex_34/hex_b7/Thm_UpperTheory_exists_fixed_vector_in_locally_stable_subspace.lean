-- Prove2me | Theorems.hex_34.hex_b7.Thm_UpperTheory_exists_fixed_vector_in_locally_stable_subspace
-- name    : UpperTheory.exists_fixed_vector_in_locally_stable_subspace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:40:24.280429+00:00
-- url     : https://prove2.me/theorems/34b7ee2e-9ea1-5431-87c4-7c265910c233
-- title:
--   Upper Theory: exists fixed vector in locally stable subspace
-- statement:
--   The Upper Theory construction uses the exists fixed vector in locally stable subspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsFixedVectorInLocallyStableSubspace.lean#L10-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsFixedVectorInLocallyStableSubspace.lean#L10-L50

import Mathlib
import Definitions.hex_c0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdmissibleLocalComponentDefiniteUnitary
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_6f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParametersUnramifiedUnitary
import Definitions.hex_ce.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_GlobFixed
import Definitions.hex_8c.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFixedVectorInLocallyStableSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.BasicNotions
open scoped TensorProduct

theorem UpperTheory.exists_fixed_vector_in_locally_stable_subspace :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (σ : Submodule ℂ (UA E n → ℂ)), IsAutRepU σ → ∀ (w : HeightOneSpectrum (𝓞 E)) (K : Subgroup (UA E n)), K ≤ locU n w → (∃ φ ∈ σ, φ ≠ 0 ∧ ∀ k ∈ K, RU E n k φ = φ) → ∀ W : Submodule ℂ (UA E n → ℂ), W ≤ σ → W ≠ ⊥ → (∀ x ∈ locU n w, ∀ φ ∈ W, RU E n x φ ∈ W) → ∃ φ ∈ W, φ ≠ 0 ∧ ∀ k ∈ K, RU E n k φ = φ := by sorry
