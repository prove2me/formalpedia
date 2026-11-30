-- Prove2me | Theorems.hex_12.hex_ed.Thm_P2M_GlobalTheory_Mem_PeriodTie_map_g__1fcbc18ba8ff
-- name    : P2M_GlobalTheory_Mem_PeriodTie_map_g__1fcbc18ba8ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:37:47.581137+00:00
-- url     : https://prove2.me/theorems/12ed5366-9611-5d50-b3bd-60d87d1a5a6f
-- title:
--   P2 M Global Theory Mem Period Tie map g  1fcbc18ba8ff: P2 M Global Theory Mem Period Tie map g  1fcbc18ba8ff
-- statement:
--   The P2 M Global Theory Mem Period Tie map g  1fcbc18ba8ff construction uses the P2 M Global Theory Mem Period Tie map g  1fcbc18ba8ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOrderThree.lean#L132-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOrderThree.lean#L132-L176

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

theorem P2M_GlobalTheory_Mem_PeriodTie_map_g__1fcbc18ba8ff (L : PeriodPair) (hΔ : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 1) {w : ℂ} {k : ℤ} (hw : w * (1 - w) = 2 * k)
    (hs : ∀ l ∈ L.lattice, w * l ∈ L.lattice) {t : ℂ} (t2 : 2 * t ∈ L.lattice) (ta : w * t ∉ L.lattice)
    (tb : (1 - w) * t ∉ L.lattice) (σ : ℂ ≃+* ℂ) (hσ : σ w = w) (h2 : σ (L.g₂ ^ 3) = L.g₂ ^ 3)
    (h3 : σ (L.g₃ ^ 2) = L.g₃ ^ 2) : σ L.g₃ = L.g₃ := by sorry

alias «GlobalTheory».«Mem».«PeriodTie».«map_g₃» := P2M_GlobalTheory_Mem_PeriodTie_map_g__1fcbc18ba8ff
