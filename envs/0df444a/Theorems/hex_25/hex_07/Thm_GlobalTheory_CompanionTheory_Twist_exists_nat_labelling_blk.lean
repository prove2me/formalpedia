-- Prove2me | Theorems.hex_25.hex_07.Thm_GlobalTheory_CompanionTheory_Twist_exists_nat_labelling_blk
-- name    : GlobalTheory.CompanionTheory.Twist.exists_nat_labelling_blk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:15:41.62085+00:00
-- url     : https://prove2.me/theorems/25071503-2620-59cf-8221-becad2cc3890
-- title:
--   Twist: exists nat labelling blk
-- statement:
--   The Twist construction uses the exists nat labelling blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsStrictBlockOrder.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsStrictBlockOrder.lean#L13-L17

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_ec.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictBlockOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Twist

theorem GlobalTheory.CompanionTheory.Twist.exists_nat_labelling_blk : ∀ {α : Type} [Fintype α] [LinearOrder α] {N : ℕ} (m : α → Type) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (e : (Σ i, m i) ≃ Fin N), ∃ β : Fin N → ℕ, ∀ x y, β x < β y ↔ blk e x < blk e y := by sorry
