-- Prove2me | Theorems.hex_16.hex_d1.Thm_GlobalTheory_GrassKernel_blockEsymm_injective
-- name    : GlobalTheory.GrassKernel.blockEsymm_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:43:32.410485+00:00
-- url     : https://prove2.me/theorems/16d1da1d-ffb2-54f5-9f27-90cd9afcf189
-- title:
--   Grass Kernel: block Esymm injective
-- statement:
--   The Grass Kernel construction uses the block Esymm injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSpanOfChernClassesOfRootsEqZero.lean#L41-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSpanOfChernClassesOfRootsEqZero.lean#L41-L77

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_fc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPolyChernRoots
import Definitions.hex_87.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfChernClassesOfRootsEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GrassKernel

theorem GlobalTheory.GrassKernel.blockEsymm_injective (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n →
    ∀ (R : Type) [CommRing R] (m : ι → ℕ), Function.Injective (blockEsymm R m) := by sorry
