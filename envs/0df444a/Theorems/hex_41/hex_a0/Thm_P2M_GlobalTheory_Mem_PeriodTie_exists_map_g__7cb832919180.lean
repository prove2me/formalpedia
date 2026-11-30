-- Prove2me | Theorems.hex_41.hex_a0.Thm_P2M_GlobalTheory_Mem_PeriodTie_exists_map_g__7cb832919180
-- name    : P2M_GlobalTheory_Mem_PeriodTie_exists_map_g__7cb832919180
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:37:50.98818+00:00
-- url     : https://prove2.me/theorems/41a09937-7123-5676-bf1d-f8171434b026
-- title:
--   P2 M Global Theory Mem Period Tie exists map g  7cb832919180: P2 M Global Theory Mem Period Tie exists map g  7cb832919180
-- statement:
--   The P2 M Global Theory Mem Period Tie exists map g  7cb832919180 construction uses the P2 M Global Theory Mem Period Tie exists map g  7cb832919180 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOrderThree.lean#L178-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOrderThree.lean#L178-L249

import Mathlib
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_90.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasRationalTorsionIffMemRange
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateI
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PeriodTie
open PeriodPair GlobalTheory.ConjPoint

theorem P2M_GlobalTheory_Mem_PeriodTie_exists_map_g__7cb832919180 (L : PeriodPair) (hΔ : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 1) {β : ℂ} {d : ℕ} (hd : d % 3 ≠ 0)
    (hβ : β ^ 2 = -d) (hs : ∀ l ∈ L.lattice, β * l ∈ L.lattice) :
    ∃ u : ℂ, u ^ 3 = 1 ∧ ∀ σ : ℂ ≃+* ℂ, σ β = β → σ (L.g₂ ^ 3) = L.g₂ ^ 3 → σ (L.g₃ ^ 2) = L.g₃ ^ 2 →
      σ (u * L.g₂) = u * L.g₂ := by sorry

alias «GlobalTheory».«Mem».«PeriodTie».«exists_map_g₂» := P2M_GlobalTheory_Mem_PeriodTie_exists_map_g__7cb832919180
