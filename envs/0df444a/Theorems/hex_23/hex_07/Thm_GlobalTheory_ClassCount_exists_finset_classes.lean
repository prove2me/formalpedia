-- Prove2me | Theorems.hex_23.hex_07.Thm_GlobalTheory_ClassCount_exists_finset_classes
-- name    : GlobalTheory.ClassCount.exists_finset_classes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:12:34.493821+00:00
-- url     : https://prove2.me/theorems/23071336-9286-5ed3-9898-590fb535afa9
-- title:
--   Class Count: exists finset classes
-- statement:
--   The Class Count construction uses the exists finset classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L399-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L399-L441

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {r : ℕ}
open BoundedBasis

theorem GlobalTheory.ClassCount.exists_finset_classes {G : Matrix (Fin r) (Fin r) K} (𝓛 : Set (Submodule (𝓞 K) (Fin r → K)))
    {B : ℝ} (hB : 0 ≤ B)
    (h𝓛 : ∀ L ∈ 𝓛, G.det ≠ 0 ∧ (∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ (herm G x y)) ∧
      ∃ v : Fin r → Fin r → K, (∀ i, v i ∈ L) ∧ LinearIndependent K v ∧
        ∀ (σ : K →+* ℂ) (i k : Fin r), ‖σ (herm G (v i) (v k))‖ ≤ B) :
    ∃ 𝒮 : Finset (Submodule (𝓞 K) (Fin r → K)), (∀ L ∈ 𝒮, L ∈ 𝓛) ∧
      (∀ L ∈ 𝓛, ∃ L₀ ∈ 𝒮, ∃ γ : GL (Fin r) K,
        (∀ x y, herm G ((γ : Matrix (Fin r) (Fin r) K) *ᵥ x)
          ((γ : Matrix (Fin r) (Fin r) K) *ᵥ y) = herm G x y) ∧
        ∀ x, x ∈ L₀ ↔ (γ : Matrix (Fin r) (Fin r) K) *ᵥ x ∈ L) ∧
      (𝒮.card : ℝ) ≤ (1 + 2 * B) ^ (2 * fdeg K * r ^ 2) * (r * B) ^ (2 * fdeg K * r ^ 2) := by sorry
