-- Prove2me | Theorems.hex_42.hex_96.Thm_GlobalTheory_CompanionTheory_DomGLVal_v_le_of_ordL_le
-- name    : GlobalTheory.CompanionTheory.DomGLVal.v_le_of_ordL_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:21:07.764294+00:00
-- url     : https://prove2.me/theorems/429630b1-207e-44b7-ba8b-51e7d3c1cac2
-- title:
--   Dom GLVal: v le of ord L le
-- statement:
--   The Dom GLVal construction uses the v le of ord L le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L151-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L151-L159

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

theorem GlobalTheory.CompanionTheory.DomGLVal.v_le_of_ordL_le {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) (h : ordL a ≤ ordL b) :
    Valued.v b ≤ Valued.v a := by sorry
