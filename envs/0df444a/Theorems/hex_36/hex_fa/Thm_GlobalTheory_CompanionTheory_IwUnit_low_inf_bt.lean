-- Prove2me | Theorems.hex_36.hex_fa.Thm_GlobalTheory_CompanionTheory_IwUnit_low_inf_bt
-- name    : GlobalTheory.CompanionTheory.IwUnit.low_inf_bt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:22.674135+00:00
-- url     : https://prove2.me/theorems/36fa99ab-959d-5b96-b9e2-f459ae155be2
-- title:
--   Iw Unit: low inf bt
-- statement:
--   The Iw Unit construction uses the low inf bt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L196-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L196-L203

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

theorem GlobalTheory.CompanionTheory.IwUnit.low_inf_bt : (lowSub : Subgroup (GL (Fin n) L)) ⊓ btSub (id : Fin n → Fin n) = ⊥ := by sorry
