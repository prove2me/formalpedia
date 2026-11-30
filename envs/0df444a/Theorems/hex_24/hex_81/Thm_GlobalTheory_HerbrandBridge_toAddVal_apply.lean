-- Prove2me | Theorems.hex_24.hex_81.Thm_GlobalTheory_HerbrandBridge_toAddVal_apply
-- name    : GlobalTheory.HerbrandBridge.toAddVal_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:36:49.892314+00:00
-- url     : https://prove2.me/theorems/24815053-143c-4be1-9159-62b5aa8bc88a
-- title:
--   Herbrand Bridge: to Add Val apply
-- statement:
--   The Herbrand Bridge construction uses the to Add Val apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemAddValuationIntegerRingNormalizedIff.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemAddValuationIntegerRingNormalizedIff.lean#L54-L56

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity Classical
noncomputable section
open GlobalTheory GlobalTheory.HerbrandBridge
variable {C : Type} [Field C]

theorem GlobalTheory.HerbrandBridge.toAddVal_apply (w : Valuation C ℝ≥0) (ℓ : C) (h0 : 0 < w ℓ) (h1 : w ℓ < 1) (x : C) :
    toAddVal w ℓ h0 h1 x =
      if x = 0 then ⊤ else ((Real.log (w x : ℝ) / Real.log (w ℓ : ℝ) : ℝ) : WithTop ℝ) := by sorry
