-- Prove2me | Theorems.hex_24.hex_b1.Thm_GlobalTheory_PrinTwo_TransStable_val_lt_iff
-- name    : GlobalTheory.PrinTwo.TransStable.val_lt_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:59:05.748659+00:00
-- url     : https://prove2.me/theorems/24b1eaca-755c-4917-9184-95ce99e8fb11
-- title:
--   Trans Stable: val lt iff
-- statement:
--   The Trans Stable construction uses the val lt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RadialElementDifferenceExists.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RadialElementDifferenceExists.lean#L24-L27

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

theorem GlobalTheory.PrinTwo.TransStable.val_lt_iff {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation k x < valuation k y ↔ ex x < ex y := by sorry
