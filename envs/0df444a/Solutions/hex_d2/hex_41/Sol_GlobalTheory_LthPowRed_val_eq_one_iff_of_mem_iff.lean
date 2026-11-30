-- Prove2me | solution 1 for GlobalTheory.LthPowRed.val_eq_one_iff_of_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:57:58.193494+00:00
-- url     : https://prove2.me/submissions/805660c3-0a5d-42ba-bb52-c6ef61ae97e6

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoetherStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimes
import Theorems.hex_b5.hex_ca.Thm_GlobalTheory_LthPowRed_mem_nonunits_iff_of_mem_iff
import Theorems.hex_ad.hex_fb.Thm_GlobalTheory_LthPowRed_val_eq_one_iff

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
namespace GlobalTheory.LthPowRed
theorem _root_.solution {K L : Type} [Field K] [Field L] (f : K →+* L)
    {A : ValuationSubring K} {B : ValuationSubring L} (hAB : ∀ a, f a ∈ B ↔ a ∈ A) (a : K) :
    B.valuation (f a) = 1 ↔ A.valuation a = 1 := by
  rw [val_eq_one_iff, val_eq_one_iff, hAB, mem_nonunits_iff_of_mem_iff f hAB]
end GlobalTheory.LthPowRed
