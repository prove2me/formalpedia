-- Prove2me | Theorems.hex_05.hex_25.Thm_GlobalTheory_ThK_SplitInv_rt_sum
-- name    : GlobalTheory.ThK.SplitInv.rt_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:46.039063+00:00
-- url     : https://prove2.me/theorems/0525bc0f-d74d-58c2-8d9c-fc18ec7e69a6
-- title:
--   Split Inv: rt sum
-- statement:
--   The Split Inv construction uses the rt sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdmissibleCompletelyReducible.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdmissibleCompletelyReducible.lean#L12-L14

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_53.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdmissibleCompletelyReducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv

theorem GlobalTheory.ThK.SplitInv.rt_sum {H : Type} [Group H] (k : H) {ι : Type} (s : Finset ι) (f : ι → H → ℂ) :
    rt k (∑ i ∈ s, f i) = ∑ i ∈ s, rt k (f i) := by sorry
