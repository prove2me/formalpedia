-- Prove2me | Theorems.hex_2f.hex_82.Thm_GlobalTheory_CompanionTheory_LocVan_locallyCompact_GL
-- name    : GlobalTheory.CompanionTheory.LocVan.locallyCompact_GL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:40:54.701855+00:00
-- url     : https://prove2.me/theorems/2f82c1cf-cdd6-5092-ae13-b783e2893c90
-- title:
--   Loc Van: locally Compact GL
-- statement:
--   The Loc Van construction uses the locally Compact GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableNilrad.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableNilrad.lean#L13-L16

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocVan.locallyCompact_GL (n : ℕ) : LocallyCompactSpace (GL (Fin n) ℂ) := by sorry
