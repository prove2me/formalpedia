-- Prove2me | Theorems.hex_1a.hex_d5.Thm_PositivityTheory_SiegelWeilFormula_Ald_index_last_equiv
-- name    : PositivityTheory.SiegelWeilFormula.Ald.index_last_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:04:24.419455+00:00
-- url     : https://prove2.me/theorems/1ad58a7d-a4f2-5e38-bc81-14bb9fe80e38
-- title:
--   Ald: index last equiv
-- statement:
--   The Ald construction uses the index last equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/BlockIndexInrLast.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/BlockIndexInrLast.lean#L18-L20

import Definitions.hex_73.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_Em0Injective
import Definitions.hex_b6.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_BlockIndexInrLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald

theorem PositivityTheory.SiegelWeilFormula.Ald.index_last_equiv {N n : ℕ} (h : n + 1 = N) : eI h (i0 h) = Sum.inr 0 := by sorry
