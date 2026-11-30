-- Prove2me | Theorems.hex_16.hex_87.Thm_GlobalTheory_HeckeFamilyMatrices_diam_normalises_lev
-- name    : GlobalTheory.HeckeFamilyMatrices.diam_normalises_lev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:08:43.587418+00:00
-- url     : https://prove2.me/theorems/1687defb-7951-51ad-b973-09824d8fa737
-- title:
--   Hecke Family Matrices: diam normalises lev
-- statement:
--   The Hecke Family Matrices construction uses the diam normalises lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondMatrixNormalizesGammaOneGammaZeroLevel.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondMatrixNormalizesGammaOneGammaZeroLevel.lean#L46-L50

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_7a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixNormalizesGammaOneGammaZeroLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.diam_normalises_lev : ∀ (N l : ℕ) (d : ZMod N) (σ : SL(2, ℤ)), IsDiam N l d σ →
    ∀ γ : Lev N l, ∃ γ' : Lev N l, mat σ * mat γ = mat γ' * mat σ := by sorry
