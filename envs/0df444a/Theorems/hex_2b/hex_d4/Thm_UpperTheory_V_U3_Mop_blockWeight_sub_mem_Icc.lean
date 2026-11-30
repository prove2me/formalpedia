-- Prove2me | Theorems.hex_2b.hex_d4.Thm_UpperTheory_V_U3_Mop_blockWeight_sub_mem_Icc
-- name    : UpperTheory.V.U3.Mop.blockWeight_sub_mem_Icc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:38:18.584063+00:00
-- url     : https://prove2.me/theorems/2bd477c4-d07b-5360-9808-3adbca525424
-- title:
--   Mop: block Weight sub mem Icc
-- statement:
--   The Mop construction uses the block Weight sub mem Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/MopBase.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/MopBase.lean#L45-L46

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.U3 UpperTheory.V.U3.Mop

theorem UpperTheory.V.U3.Mop.blockWeight_sub_mem_Icc (a b : Fin 3 ⊕ Fin 3) : -2 ≤ wt6 a - wt6 b ∧ wt6 a - wt6 b ≤ 2 := by sorry
