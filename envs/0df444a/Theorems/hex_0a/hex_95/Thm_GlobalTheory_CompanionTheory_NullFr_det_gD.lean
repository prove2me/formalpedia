-- Prove2me | Theorems.hex_0a.hex_95.Thm_GlobalTheory_CompanionTheory_NullFr_det_gD
-- name    : GlobalTheory.CompanionTheory.NullFr.det_gD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:56:42.618554+00:00
-- url     : https://prove2.me/theorems/0a958471-127c-5505-b900-e1a652ed759a
-- title:
--   Null Fr: det g D
-- statement:
--   The Null Fr construction uses the det g D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsGlGD.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsGlGD.lean#L28-L31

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

theorem GlobalTheory.CompanionTheory.NullFr.det_gD {A : Type} [CommRing A] {t : ℕ} (i : Fin t) (u : A) : (gD i u).det = u := by sorry
