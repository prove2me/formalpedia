-- Prove2me | Theorems.hex_16.hex_7f.Thm_GlobalTheory_CompanionTheory_IwUnit_mul_antiJ
-- name    : GlobalTheory.CompanionTheory.IwUnit.mul_antiJ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:23.257786+00:00
-- url     : https://prove2.me/theorems/167ffa45-45a5-5e64-ac67-5741f7bb2e9c
-- title:
--   Iw Unit: mul anti J
-- statement:
--   The Iw Unit construction uses the mul anti J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L77-L83

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwUnit.mul_antiJ (M : Matrix (Fin n) (Fin n) L) (i j : Fin n) :
    (M * antiJ L n) i j = M i (Fin.rev j) := by sorry
