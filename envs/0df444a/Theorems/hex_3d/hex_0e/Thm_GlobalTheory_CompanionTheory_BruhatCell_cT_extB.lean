-- Prove2me | Theorems.hex_3d.hex_0e.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_extB
-- name    : GlobalTheory.CompanionTheory.BruhatCell.cT_extB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:22:09.527534+00:00
-- url     : https://prove2.me/theorems/3d0ee0a5-558f-55e9-8156-3631508a8276
-- title:
--   Bruhat Cell: c T ext B
-- statement:
--   The Bruhat Cell construction uses the c T ext B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBlockMatrixTwoByTwoFinEq.lean#L152-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBlockMatrixTwoByTwoFinEq.lean#L152-L156

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatCell
variable {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.BruhatCell.cT_extB (σ : K →+* K) {n r : ℕ} (b : Matrix (Fin r) (Fin r) K) :
    cT σ (extB (n := n) b) = extB (cT σ b) := by sorry
