-- Prove2me | Theorems.hex_37.hex_cc.Thm_UpperTheory_V_Sd_sIabs
-- name    : UpperTheory.V.Sd.sIabs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:25:43.139694+00:00
-- url     : https://prove2.me/theorems/37cc412d-8aaa-5749-aa84-9d197c64cb6b
-- title:
--   Sd: s Iabs
-- statement:
--   The Sd construction uses the s Iabs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/LineOfNotIrr.lean#L81-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/LineOfNotIrr.lean#L81-L116

import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_92.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TraceZero
import Definitions.hex_66.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_LineOfNotIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.ConjugateSelfDual Formalism.MainNotions.N UpperTheory.V.Af UpperTheory.V.Sd
open scoped Matrix

theorem UpperTheory.V.Sd.sIabs :
    UpperTheory.V.Sd.SIabs := by sorry
