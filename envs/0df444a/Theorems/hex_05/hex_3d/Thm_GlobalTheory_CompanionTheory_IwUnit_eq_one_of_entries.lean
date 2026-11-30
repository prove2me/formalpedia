-- Prove2me | Theorems.hex_05.hex_3d.Thm_GlobalTheory_CompanionTheory_IwUnit_eq_one_of_entries
-- name    : GlobalTheory.CompanionTheory.IwUnit.eq_one_of_entries
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:24:56.096049+00:00
-- url     : https://prove2.me/theorems/053dbf76-2943-58a2-b5c3-355877b4f702
-- title:
--   Iw Unit: eq one of entries
-- statement:
--   The Iw Unit construction uses the eq one of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L187-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L187-L194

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

theorem GlobalTheory.CompanionTheory.IwUnit.eq_one_of_entries {g : GL (Fin n) L}
    (h1 : ∀ i j : Fin n, i ≠ j → (g : Matrix (Fin n) (Fin n) L) i j = 0)
    (h2 : ∀ i : Fin n, (g : Matrix (Fin n) (Fin n) L) i i = 1) : g = 1 := by sorry
