-- Prove2me | Theorems.hex_26.hex_1d.Thm_GlobalTheory_CompanionTheory_JSBound_column_average_quasi_invariant
-- name    : GlobalTheory.CompanionTheory.JSBound.column_average_quasi_invariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:51:59.600492+00:00
-- url     : https://prove2.me/theorems/261dace5-73d1-5915-ac66-0984d169a808
-- title:
--   JSBound: column average quasi invariant
-- statement:
--   The JSBound construction uses the column average quasi invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnAverageQuasiInvariant.lean#L80-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnAverageQuasiInvariant.lean#L80-L168

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_be.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnAverageQuasiInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound

theorem GlobalTheory.CompanionTheory.JSBound.column_average_quasi_invariant : L0 → ColumnsMirabolic → FormCoefficientStability → FormQuasiInvariantMirabolic := by sorry
