-- Prove2me | Theorems.hex_1e.hex_da.Thm_GlobalTheory_PMon_exists_pairing_Dst_Dcris_phi_one
-- name    : GlobalTheory.PMon.exists_pairing_Dst_Dcris_phi_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:46:33.678373+00:00
-- url     : https://prove2.me/theorems/1eda5ef2-1b1d-5ac7-bbfd-c5271205a6b1
-- title:
--   PMon: exists pairing Dst Dcris phi one
-- statement:
--   The PMon construction uses the exists pairing Dst Dcris phi one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPairingDstDcrisFrobeniusFixed.lean#L27-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPairingDstDcrisFrobeniusFixed.lean#L27-L90

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodRingGaloisInvariantsIffConstStatement
import Definitions.hex_4d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableLinearFormOnConstantsStatement
import Definitions.hex_84.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonVEqZeroIffExistsCrisInclStatement
import Definitions.hex_3f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusTensorCrisToSemistableCommStatement
import Definitions.hex_0c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSemistableTensorPairingOfDualStatement
import Definitions.hex_57.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableDieudonneModuleSpansTensorPeriodRingStatement
import Definitions.hex_82.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPairingDstDcrisFrobeniusFixed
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

theorem GlobalTheory.PMon.exists_pairing_Dst_Dcris_phi_one : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] (V' : Type) [AddCommGroup V'] [Module ℚ_[l] V'] [FiniteDimensional ℚ_[l] V'] (ρ : Representation ℚ_[l] ↥(GK K) V) (ρ' : Representation ℚ_[l] ↥(GK K) V') (m : V →ₗ[ℚ_[l]] V' →ₗ[ℚ_[l]] ℚ_[l]), IsDual1 (P.PD K) ρ ρ' m → IsSst P ρ → ∃ B : V ⊗[ℚ_[l]] Bst P →ₗ[ℚ_[l]] ↥(Dcris (P.PD K) ρ' ⊓ LinearMap.ker (φVB (P.PD K) (LL := ℚ_[l]) (V := V') - LinearMap.id)) →ₗ[ℚ_[l]] ℚ_[l], (∀ x ∈ Dst P ρ, ∀ w, B (monV P ℚ_[l] V x) w = 0) ∧ (∀ x ∈ Dst P ρ, ∀ w, B ((l : ℚ_[l]) • phiV P ℚ_[l] V x) w = B x w) ∧ ∀ w, (∀ x ∈ Dst P ρ, B x w = 0) → w = 0 := by sorry
