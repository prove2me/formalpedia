-- Prove2me | Theorems.hex_21.hex_11.Thm_UpperTheory_V_Af_Rs_clsEx
-- name    : UpperTheory.V.Af.Rs.clsEx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:35:18.676194+00:00
-- url     : https://prove2.me/theorems/21112e14-f064-544e-9b97-8cd68f6dac25
-- title:
--   Rs: cls Ex
-- statement:
--   The Rs construction uses the cls Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/ClsExKey.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/ClsExKey.lean#L55-L64

import Definitions.hex_76.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripInt
import Definitions.hex_85.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_ClsExKey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups

theorem UpperTheory.V.Af.Rs.clsEx :
    UpperTheory.V.Af.Rs.RowBij → UpperTheory.V.Af.Rs.ClsEx := by sorry
