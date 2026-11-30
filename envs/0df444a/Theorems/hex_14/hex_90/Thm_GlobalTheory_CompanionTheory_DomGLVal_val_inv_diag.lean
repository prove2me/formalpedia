-- Prove2me | Theorems.hex_14.hex_90.Thm_GlobalTheory_CompanionTheory_DomGLVal_val_inv_diag
-- name    : GlobalTheory.CompanionTheory.DomGLVal.val_inv_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:14:04.323304+00:00
-- url     : https://prove2.me/theorems/149086a7-b38e-55f0-b3e4-d29d523f8a64
-- title:
--   Dom GLVal: val inv diag
-- statement:
--   The Dom GLVal construction uses the val inv diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L102-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L102-L114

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

theorem GlobalTheory.CompanionTheory.DomGLVal.val_inv_diag {s : GL (Fin n) L} {e : Fin n → L} (he : ∀ i, e i ≠ 0)
    (hs : (s : Matrix (Fin n) (Fin n) L) = Matrix.diagonal e) :
    ((s⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = Matrix.diagonal (fun i => (e i)⁻¹) := by sorry
