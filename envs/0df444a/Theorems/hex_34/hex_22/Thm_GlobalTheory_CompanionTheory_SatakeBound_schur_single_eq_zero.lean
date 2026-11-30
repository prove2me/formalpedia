-- Prove2me | Theorems.hex_34.hex_22.Thm_GlobalTheory_CompanionTheory_SatakeBound_schur_single_eq_zero
-- name    : GlobalTheory.CompanionTheory.SatakeBound.schur_single_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:17.078627+00:00
-- url     : https://prove2.me/theorems/3422f5fc-1948-5eb6-95fb-3cfd1213e9f8
-- title:
--   Satake Bound: schur single eq zero
-- statement:
--   The Satake Bound construction uses the schur single eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeEsymmLMulSchur.lean#L59-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeEsymmLMulSchur.lean#L59-L77

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_30.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeEsymmLMulSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatakeBound.schur_single_eq_zero (hn : 0 < n) {m : ℤ} (h1 : 1 - (n : ℤ) ≤ m) (h2 : m ≤ -1) :
    schur (Pi.single (⟨0, hn⟩ : Fin n) m) = 0 := by sorry
