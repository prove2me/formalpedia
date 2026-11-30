-- Prove2me | Theorems.hex_02.hex_e8.Thm_GlobalTheory_CompanionTheory_SatPow_IwFact_diag_conj_apply
-- name    : GlobalTheory.CompanionTheory.SatPow.IwFact.diag_conj_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:31:26.423215+00:00
-- url     : https://prove2.me/theorems/02e85604-8dfa-4995-b999-db7e35a902f4
-- title:
--   Iw Fact: diag conj apply
-- statement:
--   The Iw Fact construction uses the diag conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwahoriFactorization.lean#L208-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwahoriFactorization.lean#L208-L244

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.IwFact
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatPow.IwFact.diag_conj_apply {t : GL (Fin n) L} (ht : IsDiagM t) (Y : Matrix (Fin n) (Fin n) L) (a b : Fin n) :
    ((t⁻¹).val * Y * t.val) a b = ((t : Matrix (Fin n) (Fin n) L) a a)⁻¹ * Y a b * (t : Matrix (Fin n) (Fin n) L) b b ∧
      (t : Matrix (Fin n) (Fin n) L) a a ≠ 0 := by sorry
