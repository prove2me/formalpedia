-- Prove2me | Theorems.hex_20.hex_34.Thm_GlobalTheory_CompanionTheory_CliffModel_annM_conj
-- name    : GlobalTheory.CompanionTheory.CliffModel.annM_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:28:17.365432+00:00
-- url     : https://prove2.me/theorems/20347eb0-5d74-45d4-b588-6571b525c1f2
-- title:
--   Cliff Model: ann M conj
-- statement:
--   The Cliff Model construction uses the ann M conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCliffordLowestVector.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCliffordLowestVector.lean#L26-L27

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

theorem GlobalTheory.CompanionTheory.CliffModel.annM_conj : annMᴴ = !![0, 0; 1, 0] := by sorry
