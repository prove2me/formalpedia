-- Prove2me | Theorems.hex_1b.hex_e8.Thm_GlobalTheory_CompanionTheory_TorusChar_isUni_conj
-- name    : GlobalTheory.CompanionTheory.TorusChar.isUni_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:27:09.053907+00:00
-- url     : https://prove2.me/theorems/1be8d3d3-39cf-5848-8905-393c84538e81
-- title:
--   Torus Char: is Uni conj
-- statement:
--   The Torus Char construction uses the is Uni conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L50-L61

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

theorem GlobalTheory.CompanionTheory.TorusChar.isUni_conj {n : ℕ} {s u : GL (Fin n) L} (hs : IsDiagM s) (hu : IsUniM u) : IsUniM (s * u * s⁻¹) := by sorry
