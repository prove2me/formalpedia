-- Prove2me | Theorems.hex_2a.hex_d5.Thm_GlobalTheory_LthPowRed_not_both_nonunits
-- name    : GlobalTheory.LthPowRed.not_both_nonunits
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:50:00.084649+00:00
-- url     : https://prove2.me/theorems/2ad5196e-ee0f-5c15-9b62-6b0e74e77ee0
-- title:
--   Lth Pow Red: not both nonunits
-- statement:
--   The Lth Pow Red construction uses the not both nonunits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonLthPowerReductionAlmostAllPrimes.lean#L66-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonLthPowerReductionAlmostAllPrimes.lean#L66-L80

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

theorem GlobalTheory.LthPowRed.not_both_nonunits {F : Type} [Field F] (V : ValuationSubring F) {q l : ℕ} (hq : q.Prime)
    (hl : l.Prime) (hql : q ≠ l) (h1 : (q : F) ∈ V.nonunits) (h2 : (l : F) ∈ V.nonunits) : False := by sorry
