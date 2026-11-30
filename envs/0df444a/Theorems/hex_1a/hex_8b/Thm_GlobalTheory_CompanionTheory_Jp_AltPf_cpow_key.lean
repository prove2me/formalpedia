-- Prove2me | Theorems.hex_1a.hex_8b.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_cpow_key
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.cpow_key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:53:19.413178+00:00
-- url     : https://prove2.me/theorems/1a8b623d-fb3c-56b3-8462-c3070a238b63
-- title:
--   Alt Pf: cpow key
-- statement:
--   The Alt Pf construction uses the cpow key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L223-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L223-L244

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.AltPf.cpow_key {q : ℕ} (hq : 0 < q) (H : ℝ≥0) (a b : ℕ) (u : ℂ)
    (e : H * (q : ℝ≥0) ^ (2 * b) = (q : ℝ≥0) ^ (2 * a)) :
    ((H : ℝ) : ℂ) ^ u = (q : ℂ) ^ (((a : ℂ) - b) * (2 * u)) := by sorry
