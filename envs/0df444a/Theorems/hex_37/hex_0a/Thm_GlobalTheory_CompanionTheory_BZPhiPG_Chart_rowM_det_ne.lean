-- Prove2me | Theorems.hex_37.hex_0a.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Chart_rowM_det_ne
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Chart.rowM_det_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:37:39.214139+00:00
-- url     : https://prove2.me/theorems/370aa6eb-eea1-557f-b7bb-cc91acb063d2
-- title:
--   Chart: row M det ne
-- statement:
--   The Chart construction uses the row M det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOnRowM.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOnRowM.lean#L22-L32

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_a0.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirProj
import Definitions.hex_32.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnRowM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Chart
open GlobalTheory.CompanionTheory.BZPhiPG.Cells
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Chart.rowM_det_ne {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι → k) (c j : ι) (hc : ρ c ≠ 0) :
    (rowM ρ c j).det ≠ 0 := by sorry
