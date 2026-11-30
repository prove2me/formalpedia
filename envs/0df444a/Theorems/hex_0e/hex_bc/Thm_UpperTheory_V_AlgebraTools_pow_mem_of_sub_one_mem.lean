-- Prove2me | Theorems.hex_0e.hex_bc.Thm_UpperTheory_V_AlgebraTools_pow_mem_of_sub_one_mem
-- name    : UpperTheory.V.AlgebraTools.pow_mem_of_sub_one_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:17:20.837809+00:00
-- url     : https://prove2.me/theorems/0ebcc39a-179a-4573-97d8-69dc4cf97ee8
-- title:
--   Algebra Tools: pow mem of sub one mem
-- statement:
--   The Algebra Tools construction uses the pow mem of sub one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ProLUnits.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ProLUnits.lean#L7-L28

import Mathlib
import Definitions.hex_e8.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ProfDefs
import Definitions.hex_f8.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ProLUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct

theorem UpperTheory.V.AlgebraTools.pow_mem_of_sub_one_mem :
    ∀ (l : ℕ) (E : Type) [Ring E] (J : TwoSidedIdeal E), (l : E) ∈ J → ∀ (j : ℕ) (x : E), x - 1 ∈ J →
      x ^ l ^ j - 1 ∈ (J.asIdeal : Submodule E E) ^ (j + 1) := by sorry
