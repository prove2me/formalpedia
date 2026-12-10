-- Prove2me | Theorems.hex_2e.hex_38.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_Height_norm_one_le
-- name    : GlobalTheory.CompanionTheory.CTFin.Slice1.Height.norm_one_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:41:08.772426+00:00
-- url     : https://prove2.me/theorems/2e38cb66-8649-5ece-8f0a-27fff5fa48d6
-- title:
--   Height: norm one le
-- statement:
--   The Height construction uses the norm one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviEmbeddingHeightBound.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviEmbeddingHeightBound.lean#L11-L12

import Mathlib
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_49.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthConvolutionIntegral
import Definitions.hex_11.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEmbeddingHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice1 GlobalTheory.CompanionTheory.CTFin.Slice1.Height
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.Slice1.Height.norm_one_le : ‖(1 : Cinf E)‖ ≤ 1 := by sorry
