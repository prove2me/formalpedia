-- Prove2me | Theorems.hex_39.hex_0f.Thm_UpperTheory_V_Af_Rs_cmp
-- name    : UpperTheory.V.Af.Rs.cmp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:41.977307+00:00
-- url     : https://prove2.me/theorems/390f9ddd-3f7d-5405-85cb-a5c805f54c5c
-- title:
--   Rs: cmp
-- statement:
--   The Rs construction uses the cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/Imports.lean#L6-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/Imports.lean#L6-L51

import Definitions.hex_76.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripInt
import Definitions.hex_21.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.Af UpperTheory.V.Sd
open scoped ComplexConjugate

theorem UpperTheory.V.Af.Rs.cmp :
    UpperTheory.V.Af.Rs.RankSum → UpperTheory.V.Af.Rs.Rankin → UpperTheory.V.Af.Rs.ArFact → UpperTheory.V.Af.Rs.ArSum → UpperTheory.V.Af.Rs.Cmp := by sorry
