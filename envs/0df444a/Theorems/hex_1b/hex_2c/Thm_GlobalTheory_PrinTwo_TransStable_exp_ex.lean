-- Prove2me | Theorems.hex_1b.hex_2c.Thm_GlobalTheory_PrinTwo_TransStable_exp_ex
-- name    : GlobalTheory.PrinTwo.TransStable.exp_ex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:59:06.679867+00:00
-- url     : https://prove2.me/theorems/1b2cb821-642c-48c1-aea7-1fceab422159
-- title:
--   Trans Stable: exp ex
-- statement:
--   The Trans Stable construction uses the exp ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RadialElementDifferenceExists.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RadialElementDifferenceExists.lean#L14-L17

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.TransStable
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.TransStable.exp_ex {x : k} (hx : x ≠ 0) :
    WithZero.exp (ex x) = IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt k (valuation k x) := by sorry
