-- Prove2me | Theorems.hex_40.hex_f7.Thm_GlobalTheory_CompanionTheory_IwUnit_isClosed_GU
-- name    : GlobalTheory.CompanionTheory.IwUnit.isClosed_GU
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:15.181463+00:00
-- url     : https://prove2.me/theorems/40f7d72d-7ab9-5e8e-99de-5e404fd35495
-- title:
--   Iw Unit: is Closed GU
-- statement:
--   The Iw Unit construction uses the is Closed GU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L235-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L235-L240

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
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwUnit.isClosed_GU {σ : L →+* L} (hv : ∀ x, Valued.v (σ x) = Valued.v x) :
    IsClosed ((GU σ n : Subgroup (GL (Fin n) L)) : Set (GL (Fin n) L)) := by sorry
