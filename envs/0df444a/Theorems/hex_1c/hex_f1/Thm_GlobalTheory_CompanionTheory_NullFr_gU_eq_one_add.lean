-- Prove2me | Theorems.hex_1c.hex_f1.Thm_GlobalTheory_CompanionTheory_NullFr_gU_eq_one_add
-- name    : GlobalTheory.CompanionTheory.NullFr.gU_eq_one_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:36:18.291679+00:00
-- url     : https://prove2.me/theorems/1cf1d64f-8712-58dd-be46-6450d1bb58be
-- title:
--   Null Fr: g U eq one add
-- statement:
--   The Null Fr construction uses the g U eq one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GUEqOneAdd.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GUEqOneAdd.lean#L8-L13

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_9d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GUEqOneAdd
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

theorem GlobalTheory.CompanionTheory.NullFr.gU_eq_one_add {A : Type} [CommRing A] {t : ℕ} (i : Fin t) (c₀ : Fin t → A) :
    gU i c₀ = 1 + Matrix.replicateCol Unit c₀ * Matrix.replicateRow Unit (Pi.single i (1 : A) : Fin t → A) := by sorry
