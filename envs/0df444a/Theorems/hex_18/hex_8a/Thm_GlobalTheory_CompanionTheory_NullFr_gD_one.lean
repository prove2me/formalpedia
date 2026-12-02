-- Prove2me | Theorems.hex_18.hex_8a.Thm_GlobalTheory_CompanionTheory_NullFr_gD_one
-- name    : GlobalTheory.CompanionTheory.NullFr.gD_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T16:56:11.067175+00:00
-- url     : https://prove2.me/theorems/188afad5-1dee-5d90-ae43-8c708cece875
-- title:
--   Null Fr: g D one
-- statement:
--   The Null Fr construction uses the g D one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsGlGD.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsGlGD.lean#L18-L26

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_fd.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGlGD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr

theorem GlobalTheory.CompanionTheory.NullFr.gD_one {A : Type} [CommRing A] {t : ℕ} (i : Fin t) : gD i (1 : A) = 1 := by sorry
