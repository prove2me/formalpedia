-- Prove2me | Theorems.hex_0c.hex_65.Thm_UpperTheory_exists_irreducible_subrep_hecke_eigen_of_invariant_form
-- name    : UpperTheory.exists_irreducible_subrep_hecke_eigen_of_invariant_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:27:45.174278+00:00
-- url     : https://prove2.me/theorems/0c65c577-6c27-50bf-9881-97a50b73a5e3
-- title:
--   Upper Theory: exists irreducible subrep hecke eigen of invariant form
-- statement:
--   The Upper Theory construction uses the exists irreducible subrep hecke eigen of invariant form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsIrreducibleSubrepHeckeEigenOfInvariantForm.lean#L9-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsIrreducibleSubrepHeckeEigenOfInvariantForm.lean#L9-L255

import Mathlib
import Definitions.hex_72.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialOfNeBot
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_ac.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFiniteStatement
import Definitions.hex_0e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSubrepFixedOfUnitary
import Definitions.hex_4d.hex_9e.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsIrreducibleSubrepHeckeEigenOfInvariantForm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU

theorem UpperTheory.exists_irreducible_subrep_hecke_eigen_of_invariant_form :
    ∀ (H W : Type) [Group H] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ H W) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ),
        (∀ v, B v v = 0 → v = 0) → (∀ g u v, B (ρ g u) (ρ g v) = B u v) →
        (∀ v, ∃ K : Subgroup H, (∀ k ∈ K, ρ k v = v) ∧ FiniteDimensional ℂ (GlobalTheory.PRep.fixed ρ K) ∧ ∀ w, (Set.range fun k : K => ρ k w).Finite) →
        ∀ x : W, x ≠ 0 → ∃ U : Submodule ℂ W, (∀ g, ∀ u ∈ U, ρ g u ∈ U) ∧ (∀ N ≤ U, (∀ g, ∀ u ∈ N, ρ g u ∈ N) → N = ⊥ ∨ N = U) ∧
          ∃ f ∈ U, f ≠ 0 ∧ ∀ (κ : Type) (s : Finset κ) (y : κ → H) (c : ℂ), ∑ i ∈ s, ρ (y i) x = c • x → ∑ i ∈ s, ρ (y i) f = c • f := by sorry
