-- Prove2me | Theorems.hex_0b.hex_52.Thm_GlobalTheory_CompanionTheory_IwUnit_theta_val
-- name    : GlobalTheory.CompanionTheory.IwUnit.theta_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:27:08.014365+00:00
-- url     : https://prove2.me/theorems/0b52ab4a-b6d1-437a-8747-62accaad3b08
-- title:
--   Iw Unit: theta val
-- statement:
--   The Iw Unit construction uses the theta val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L121-L123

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

theorem GlobalTheory.CompanionTheory.IwUnit.theta_val (σ : L →+* L) (g : GL (Fin n) L) :
    ((theta σ g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      tau σ ((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) := by sorry
