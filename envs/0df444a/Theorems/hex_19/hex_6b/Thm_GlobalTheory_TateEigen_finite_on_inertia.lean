-- Prove2me | Theorems.hex_19.hex_6b.Thm_GlobalTheory_TateEigen_finite_on_inertia
-- name    : GlobalTheory.TateEigen.finite_on_inertia
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:15:29.868174+00:00
-- url     : https://prove2.me/theorems/196ba6ab-bfe1-56bb-9b0f-dc8139a3b49f
-- title:
--   Tate Eigen: finite on inertia
-- statement:
--   The Tate Eigen construction uses the finite on inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateCharacterFiniteOnInertiaOfEigenvector.lean#L44-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateCharacterFiniteOnInertiaOfEigenvector.lean#L44-L105

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_b5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AxLemmaPadicComplexFixedElementApproximationStatement
import Definitions.hex_c0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAlgHomSubDvdOfXDvdStatement
import Definitions.hex_95.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateEstimateGaloisEigenvectorCLTateStatement
import Definitions.hex_d8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPartialTraceGeometricLeStatement
import Definitions.hex_46.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowPrimePowSubOneStatement
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateCharacterFiniteOnInertiaOfEigenvector
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.TateEigen
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.TateEigen.finite_on_inertia : ∀ (l : ℕ) [Fact l.Prime] (η : GQ l →* ℤ_[l]ˣ) (y : ℂ_[l]), y ≠ 0 →
    (∀ g : GQ l, Per.σC g y = algebraMap ℚ_[l] ℂ_[l] ((η g : ℤ_[l]) : ℚ_[l]) * y) →
    ∃ N : ℕ, 0 < N ∧ ∀ γ ∈ (MaximalUnramifiedExtension l).fixingSubgroup, η γ ^ N = 1 := by sorry
