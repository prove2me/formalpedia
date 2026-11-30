-- Prove2me | Theorems.hex_23.hex_ff.Thm_GlobalTheory_CompanionTheory_DomGLVal_upper_facts
-- name    : GlobalTheory.CompanionTheory.DomGLVal.upper_facts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:19:32.57422+00:00
-- url     : https://prove2.me/theorems/23ff7dec-ed42-4769-bfc9-67f3720098c5
-- title:
--   Dom GLVal: upper facts
-- statement:
--   The Dom GLVal construction uses the upper facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L331-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L331-L334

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

theorem GlobalTheory.CompanionTheory.DomGLVal.upper_facts (hJ : D.J = IwGL L n) (hN : ∀ g, g ∈ D.N ↔ IsUniM g) {x : GL (Fin n) L}
    (hx : x ∈ D.J ⊓ D.N) : IsUniM x ∧ IsUniM x⁻¹ ∧ Integ x ∧ Integ x⁻¹ := by sorry
