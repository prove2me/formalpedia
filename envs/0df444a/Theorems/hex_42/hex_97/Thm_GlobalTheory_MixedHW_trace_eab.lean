-- Prove2me | Theorems.hex_42.hex_97.Thm_GlobalTheory_MixedHW_trace_eab
-- name    : GlobalTheory.MixedHW.trace_eab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:17:33.932519+00:00
-- url     : https://prove2.me/theorems/4297162c-57b1-5f5f-831f-95a0681130f5
-- title:
--   Mixed HW: trace eab
-- statement:
--   The Mixed HW construction uses the trace eab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L52-L55

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_d7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliHighestWeightVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CompactHarm
open GlobalTheory GlobalTheory.MixedHW
variable {P Q R S : ℕ}

theorem GlobalTheory.MixedHW.trace_eab {p q : ℕ} (a b : Ix p q) : (Eab a b : Mat p q).trace = if a = b then 1 else 0 := by sorry
