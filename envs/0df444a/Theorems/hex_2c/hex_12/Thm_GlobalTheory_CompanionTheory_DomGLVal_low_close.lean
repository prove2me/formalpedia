-- Prove2me | Theorems.hex_2c.hex_12.Thm_GlobalTheory_CompanionTheory_DomGLVal_low_close
-- name    : GlobalTheory.CompanionTheory.DomGLVal.low_close
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:14:06.405057+00:00
-- url     : https://prove2.me/theorems/2c12ae94-3e04-5e88-9dae-a94ca6f8e1d4
-- title:
--   Dom GLVal: low close
-- statement:
--   The Dom GLVal construction uses the low close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L233-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L233-L246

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

theorem GlobalTheory.CompanionTheory.DomGLVal.low_close {s : GL (Fin n) L} {e : Fin n → L} (he : ∀ i, e i ≠ 0)
    (hs : (s : Matrix (Fin n) (Fin n) L) = Matrix.diagonal e) {g : GL (Fin n) L} (hg : IsLowUniM g)
    {B : WithZero (Multiplicative ℤ)}
    (h : ∀ a b, b < a → Valued.v (e a * (g : Matrix (Fin n) (Fin n) L) a b * (e b)⁻¹) ≤ B) (a b : Fin n) :
    Valued.v (((s * g * s⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a b -
      (1 : Matrix (Fin n) (Fin n) L) a b) ≤ B := by sorry
