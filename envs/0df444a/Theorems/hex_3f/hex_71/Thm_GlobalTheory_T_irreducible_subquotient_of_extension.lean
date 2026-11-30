-- Prove2me | Theorems.hex_3f.hex_71.Thm_GlobalTheory_T_irreducible_subquotient_of_extension
-- name    : GlobalTheory.T.irreducible_subquotient_of_extension
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:49:27.839135+00:00
-- url     : https://prove2.me/theorems/3f71084d-aff0-5518-adc1-02f2879c888d
-- title:
--   T: irreducible subquotient of extension
-- statement:
--   The T construction uses the irreducible subquotient of extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSubquotientOfExtensionStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSubquotientOfExtensionStatement.lean#L6-L9

import Mathlib
import Definitions.hex_68.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientOfExtension
import Definitions.hex_47.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitImgMono
import Definitions.hex_a2.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientOfExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.BZNuPair
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.irreducible_subquotient_of_extension : ∀ (G V W : Type) [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (A B : Subrepresentation ρ), A ≤ B → σ.IsIrreducible → IsSubquotient σ B.toRepresentation →
    IsSubquotient σ A.toRepresentation ∨ IsSubquotient σ (subQuot B A) := by sorry
