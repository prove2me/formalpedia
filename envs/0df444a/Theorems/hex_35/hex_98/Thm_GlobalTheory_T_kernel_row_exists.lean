-- Prove2me | Theorems.hex_35.hex_98.Thm_GlobalTheory_T_kernel_row_exists
-- name    : GlobalTheory.T.kernel_row_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:45:41.518424+00:00
-- url     : https://prove2.me/theorems/35984583-ff63-58d7-8c2b-7360b13ba54a
-- title:
--   T: kernel row exists
-- statement:
--   The T construction uses the kernel row exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowExistsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowExistsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_af.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowExists
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_a2.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernel_row_exists : GlobalTheory.CompanionTheory.KerFc.FactorRapid → GlobalTheory.CompanionTheory.KerFc.EvAdj → GlobalTheory.CompanionTheory.KerFc.RowExists := by sorry
