-- Prove2me | Theorems.hex_0d.hex_b3.Thm_GlobalTheory_CompanionTheory_GelLevi_word_levi
-- name    : GlobalTheory.CompanionTheory.GelLevi.word_levi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:59:47.668852+00:00
-- url     : https://prove2.me/theorems/0db3e5c2-e283-55e6-a980-ba36ee50e910
-- title:
--   Gel Levi: word levi
-- statement:
--   The Gel Levi construction uses the word levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L97-L108

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
variable {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]
variable (T : ι → ι → Module.End R M) (blk : ι → ℕ) (F Z : AddSubgroup M)

theorem GlobalTheory.CompanionTheory.GelLevi.word_levi (lev : ∀ a b, blk a = blk b → ∀ x ∈ Z, T a b x ∈ Z) (w : List (ι × ι))
    (h : ∀ q ∈ w, ¬ blk q.1 < blk q.2) (hw : 0 ≤ wordWt blk w) {f : M} (hf : f ∈ Z) :
    wordOp T w f ∈ Z := by sorry
