-- Prove2me | Theorems.hex_17.hex_a6.Thm_GlobalTheory_LthPowRed_natCast_mem_nonunits_of_primitive
-- name    : GlobalTheory.LthPowRed.natCast_mem_nonunits_of_primitive
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:38:55.214118+00:00
-- url     : https://prove2.me/theorems/17a6892f-3e0c-4d66-811e-1e14f5ed5936
-- title:
--   Lth Pow Red: nat Cast mem nonunits of primitive
-- statement:
--   The Lth Pow Red construction uses the nat Cast mem nonunits of primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonLthPowerReductionAlmostAllPrimes.lean#L82-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonLthPowerReductionAlmostAllPrimes.lean#L82-L99

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoetherStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.LthPowRed
open Polynomial

theorem GlobalTheory.LthPowRed.natCast_mem_nonunits_of_primitive {F : Type} [Field F] (V : ValuationSubring F) {l : ℕ}
    (hl : 1 < l) {ζ : F} (hζ : IsPrimitiveRoot ζ l) (hV : ζ - 1 ∈ V.nonunits) :
    (l : F) ∈ V.nonunits := by sorry
