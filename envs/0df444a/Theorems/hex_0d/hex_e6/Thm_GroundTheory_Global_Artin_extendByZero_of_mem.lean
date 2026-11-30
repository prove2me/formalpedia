-- Prove2me | Theorems.hex_0d.hex_e6.Thm_GroundTheory_Global_Artin_extendByZero_of_mem
-- name    : GroundTheory.Global.Artin.extendByZero_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T01:44:58.642938+00:00
-- url     : https://prove2.me/theorems/0de6d806-7480-45f5-8c7b-910b09c65f02
-- title:
--   Artin: extend By Zero of mem
-- statement:
--   The Artin construction uses the extend By Zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Mackey.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Mackey.lean#L32-L35

import Mathlib
import Definitions.hex_1e.hex_06.Def_GroundTheory_LocalFields_BrauerInductionInduced
import Definitions.hex_53.hex_31.Def_GroundTheory_TateCohomology_DoubleCosetSum
import Definitions.hex_4d.hex_99.Def_GroundTheory_GlobalFields_Artin_Mackey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
open GroundTheory.LocalField
variable {G : Type*} [Group G]

theorem GroundTheory.Global.Artin.extendByZero_of_mem (H : Subgroup G) (f : H → ℂ) {g : G} (hg : g ∈ H) :
    extendByZero H f g = f ⟨g, hg⟩ := by sorry
