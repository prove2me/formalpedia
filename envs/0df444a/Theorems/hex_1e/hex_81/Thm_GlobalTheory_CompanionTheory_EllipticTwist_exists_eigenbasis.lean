-- Prove2me | Theorems.hex_1e.hex_81.Thm_GlobalTheory_CompanionTheory_EllipticTwist_exists_eigenbasis
-- name    : GlobalTheory.CompanionTheory.EllipticTwist.exists_eigenbasis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:37:04.100479+00:00
-- url     : https://prove2.me/theorems/1e81fd66-6f4d-5cad-91fb-5eefb09fb2c7
-- title:
--   Elliptic Twist: exists eigenbasis
-- statement:
--   The Elliptic Twist construction uses the exists eigenbasis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEigenbasis.lean#L12-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEigenbasis.lean#L12-L45

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_cb.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEigenbasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EllipticTwist

theorem GlobalTheory.CompanionTheory.EllipticTwist.exists_eigenbasis {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (hs : N.charpoly.Separable) :
    ∃ (h : GL (Fin n) ℂ) (γ : Fin n → ℂ), Function.Injective γ ∧ (∀ i, N.charpoly.IsRoot (γ i)) ∧
      N * h.val = h.val * diagonal γ := by sorry
