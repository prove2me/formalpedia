-- Prove2me | Theorems.hex_26.hex_f6.Thm_GlobalTheory_T_modUniformiser_cocycles_finite_classes_local
-- name    : GlobalTheory.T.modUniformiser_cocycles_finite_classes_local
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:05:12.865349+00:00
-- url     : https://prove2.me/theorems/26f60ac4-1750-4629-8ee9-3342f66734a6
-- title:
--   T: mod Uniformiser cocycles finite classes local
-- statement:
--   The T construction uses the mod Uniformiser cocycles finite classes local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModUniformiserCocyclesFiniteClassesLocalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModUniformiserCocyclesFiniteClassesLocalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModUniformiserCocyclesFiniteClassesLocal
import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_3b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1H2Local
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModUniformiserCocyclesFiniteClassesLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.modUniformiser_cocycles_finite_classes_local : Formalism.GaloisCohomology.LocalTateDualityK → ∀ {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}, FiniteDimensional ℚ_[p] K → ∀ {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul O M] [CompactSpace M] {G : Type} [Group G] [TopologicalSpace G] (i : G ≃ₜ* Formalism.GaloisCohomology.GK p K) (ρ : Representation O G M), ContAction ρ → ∀ (ϖ : O), (p : O) ∈ Ideal.span {ϖ} → IsOpen (LinearMap.range (LinearMap.lsmul O M ϖ) : Set M) → ∃ s : Finset (Z1 ρ), ∀ c : Z1 ρ, ∃ i ∈ s, ∃ x : M, ∀ g, (c : G → M) g - (i : G → M) g - (ρ g x - x) ∈ LinearMap.range (LinearMap.lsmul O M ϖ) := by sorry
