-- Prove2me | Theorems.hex_21.hex_cc.Thm_GlobalTheory_CompanionTheory_LocVan_Slice_continuous_dg
-- name    : GlobalTheory.CompanionTheory.LocVan.Slice.continuous_dg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:31.461258+00:00
-- url     : https://prove2.me/theorems/21cc3e9d-ae5e-52d1-9dd4-4c4665dfad0c
-- title:
--   Slice: continuous dg
-- statement:
--   The Slice construction uses the continuous dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjCompactOfDiagonalNilradical.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjCompactOfDiagonalNilradical.lean#L15-L16

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_1e.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjCompactOfDiagonalNilradical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Slice

theorem GlobalTheory.CompanionTheory.LocVan.Slice.continuous_dg {n : ℕ} : Continuous (dg (n := n)) := by sorry
