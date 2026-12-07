-- Prove2me | Theorems.hex_2b.hex_f3.Thm_GlobalTheory_PMon_exists_stCocycles_lower
-- name    : GlobalTheory.PMon.exists_stCocycles_lower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:23.088516+00:00
-- url     : https://prove2.me/theorems/2bf35aba-27c6-50e1-8923-90bf0cdf7e58
-- title:
--   PMon: exists st Cocycles lower
-- statement:
--   The PMon construction uses the exists st Cocycles lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistableCocyclesBetweenBlochKatoAndContinuous.lean#L32-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistableCocyclesBetweenBlochKatoAndContinuous.lean#L32-L85

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalDstOfIsSstStatement
import Definitions.hex_3b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisPhiFixedAddFinrankMonLeStatement
import Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableCocycleOfFrobeniusMonodromyPairStatement
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankAddLeFinrankRangeAddOfComapLeStatement
import Definitions.hex_84.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonVEqZeroIffExistsCrisInclStatement
import Definitions.hex_ef.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryDeRhamOfCoboundarySemistableStatement
import Definitions.hex_80.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableCocyclesBetweenBlochKatoAndContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.exists_stCocycles_lower : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [ContinuousAdd V] [ContinuousConstSMul ℚ_[l] V] (V' : Type) [AddCommGroup V'] [Module ℚ_[l] V'] [FiniteDimensional ℚ_[l] V'] (ρ : Representation ℚ_[l] ↥(GK K) V) (ρ' : Representation ℚ_[l] ↥(GK K) V') (m : V →ₗ[ℚ_[l]] V' →ₗ[ℚ_[l]] ℚ_[l]), (∀ v : V, Continuous fun g => ρ g v) → IsDual1 (P.PD K) ρ ρ' m → IsSst P ρ → Module.Finite ℚ_[l] ↥(continuousCocycles ρ) → ∃ S : Submodule ℚ_[l] (↥(GK K) → V), finiteCocycles (P.PD K) ρ ≤ S ∧ S ≤ continuousCocycles ρ ∧ (∀ c ∈ S, ∃ z : V ⊗[ℚ_[l]] Bst P, ∀ g, c g ⊗ₜ[ℚ_[l]] (1 : Bst P) = stRep P ρ g z - z) ∧ (∀ c ∈ S, ∃ b : V ⊗[ℚ_[l]] P.R.BdR, ∀ g, c g ⊗ₜ[ℚ_[l]] (1 : P.R.BdR) = actVdR (P.PD K) ρ g b - b) ∧ finrank ℚ_[l] ↥(finiteCocycles (P.PD K) ρ) + finrank ℚ_[l] ↥(Dcris (P.PD K) ρ' ⊓ LinearMap.ker (φVB (P.PD K) (LL := ℚ_[l]) (V := V') - LinearMap.id)) ≤ finrank ℚ_[l] ↥S := by sorry
