-- Prove2me | Theorems.hex_1f.hex_a5.Thm_GlobalTheory_CompanionTheory_Ggeo_FrameDet_matrix_eq_of_linearIndependent
-- name    : GlobalTheory.CompanionTheory.Ggeo.FrameDet.matrix_eq_of_linearIndependent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:14.253989+00:00
-- url     : https://prove2.me/theorems/1fa53b1c-bea2-4634-8ca5-7867a9cc6db8
-- title:
--   Frame Det: matrix eq of linear Independent
-- statement:
--   The Frame Det construction uses the matrix eq of linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MatrixEqOfLinearIndependent.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MatrixEqOfLinearIndependent.lean#L15-L22

import Mathlib
import Definitions.hex_b0.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MatrixEqOfLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.FrameDet
open scoped BigOperators

theorem GlobalTheory.CompanionTheory.Ggeo.FrameDet.matrix_eq_of_linearIndependent {Ω M : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    {n : ℕ} {w : Fin n → M} (hw : LinearIndependent Ω w)
    {C D : Matrix (Fin n) (Fin n) Ω}
    (h : ∀ i, ∑ j, C i j • w j = ∑ j, D i j • w j) : C = D := by sorry
