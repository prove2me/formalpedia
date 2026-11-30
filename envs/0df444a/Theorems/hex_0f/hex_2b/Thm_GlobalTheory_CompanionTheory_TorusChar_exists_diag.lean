-- Prove2me | Theorems.hex_0f.hex_2b.Thm_GlobalTheory_CompanionTheory_TorusChar_exists_diag
-- name    : GlobalTheory.CompanionTheory.TorusChar.exists_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:27:22.382735+00:00
-- url     : https://prove2.me/theorems/0f2b4e91-ed4d-59eb-b181-adbbecd30737
-- title:
--   Torus Char: exists diag
-- statement:
--   The Torus Char construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L12-L17

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCharacterFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusChar
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.CompanionTheory.TorusChar.exists_diag {n : ℕ} {g : GL (Fin n) L} (h : IsDiagM g) :
    (g : Matrix (Fin n) (Fin n) L) = Matrix.diagonal (fun i => (g : Matrix (Fin n) (Fin n) L) i i) := by sorry
