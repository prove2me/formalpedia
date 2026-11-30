-- Prove2me | Theorems.hex_06.hex_2b.Thm_GlobalTheory_CompanionTheory_DomGLVal_strict_core
-- name    : GlobalTheory.CompanionTheory.DomGLVal.strict_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:18:32.604051+00:00
-- url     : https://prove2.me/theorems/062bc8c2-4458-438e-aa79-2399eec56ace
-- title:
--   Dom GLVal: strict core
-- statement:
--   The Dom GLVal construction uses the strict core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L380-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L380-L433

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DomGLVal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable (D : CassData (GL (Fin n) L))

theorem GlobalTheory.CompanionTheory.DomGLVal.strict_core (hJ : D.J = IwGL L n) (hN : ∀ g, g ∈ D.N ↔ IsUniM g) (hNm : ∀ g, g ∈ D.Nm ↔ IsLowUniM g)
    (hT : ∀ g, g ∈ D.T ↔ IsDiagM g) (τ : GL (Fin n) L) (hτ : τ ∈ D.T) (hst : IsStrictDom τ) :
    (∀ x ∈ D.N, ∃ j : ℕ, τ ^ j * x * (τ ^ j)⁻¹ ∈ D.J ⊓ D.N) ∧
      ∀ U : Set (GL (Fin n) L), IsOpen U → (1 : GL (Fin n) L) ∈ U →
        ∃ j : ℕ, ∀ x ∈ D.J ⊓ D.Nm, (τ ^ j)⁻¹ * x * τ ^ j ∈ U := by sorry
