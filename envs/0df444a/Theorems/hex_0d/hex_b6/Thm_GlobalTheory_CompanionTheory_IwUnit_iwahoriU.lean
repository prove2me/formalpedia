-- Prove2me | Theorems.hex_0d.hex_b6.Thm_GlobalTheory_CompanionTheory_IwUnit_iwahoriU
-- name    : GlobalTheory.CompanionTheory.IwUnit.iwahoriU
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:22.322413+00:00
-- url     : https://prove2.me/theorems/0db67ca6-87b0-5e02-a486-12409b7b19ac
-- title:
--   Iw Unit: iwahori U
-- statement:
--   The Iw Unit construction uses the iwahori U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L289-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L289-L309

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

theorem GlobalTheory.CompanionTheory.IwUnit.iwahoriU : PositivityTheory.SphericalProduct.IwahoriU := by sorry
