-- Prove2me | Theorems.hex_44.hex_c5.Thm_GlobalTheory_HerbrandBridge_evalVec_sub
-- name    : GlobalTheory.HerbrandBridge.evalVec_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:50.993406+00:00
-- url     : https://prove2.me/theorems/44c5b899-b3b4-493c-921f-a32108362f69
-- title:
--   Herbrand Bridge: eval Vec sub
-- statement:
--   The Herbrand Bridge construction uses the eval Vec sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemAddValuationIntegerRingNormalizedIff.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemAddValuationIntegerRingNormalizedIff.lean#L114-L117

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
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference (freeLattice unif IsFiltration filSpace eigenSub eigenQuot lie quotMap addVal
  DetRel IsLatticeBasis HasVal)
variable {C : Type} [Field C] {S : Type} [Fintype S] [DecidableEq S]

theorem GlobalTheory.HerbrandBridge.evalVec_sub {v : AddValuation C (WithTop ℝ)} (a : S → Int0 v) (N : ℕ)
    (x y : Fin N → RS a) : evalVec a N (x - y) = evalVec a N x - evalVec a N y := by sorry
