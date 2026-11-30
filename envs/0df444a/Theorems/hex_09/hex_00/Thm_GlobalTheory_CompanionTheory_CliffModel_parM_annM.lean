-- Prove2me | Theorems.hex_09.hex_00.Thm_GlobalTheory_CompanionTheory_CliffModel_parM_annM
-- name    : GlobalTheory.CompanionTheory.CliffModel.parM_annM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:11:47.593377+00:00
-- url     : https://prove2.me/theorems/0900f844-c0ec-513b-a3f5-0aef699e6447
-- title:
--   Cliff Model: par M ann M
-- statement:
--   The Cliff Model construction uses the par M ann M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCliffordLowestVector.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCliffordLowestVector.lean#L39-L40

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_4d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCliffordLowestVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CliffModel
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount

theorem GlobalTheory.CompanionTheory.CliffModel.parM_annM : parM * annM + annM * parM = 0 := by sorry
