-- Prove2me | Theorems.hex_48.hex_65.Thm_GroundTheory_Automorphic_continuous_iwasawaDelta_diagPos
-- name    : GroundTheory.Automorphic.continuous_iwasawaDelta_diagPos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:16:41.115614+00:00
-- url     : https://prove2.me/theorems/486519f9-097e-51ca-a501-97c8630a58e2
-- title:
--   Automorphic: continuous iwasawa Delta diag Pos
-- statement:
--   The Automorphic construction uses the continuous iwasawa Delta diag Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L468-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L468-L482

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]

theorem GroundTheory.Automorphic.continuous_iwasawaDelta_diagPos :
    Continuous (fun a : diagPosSubgroup n 𝕜 => iwasawaDelta (a : GL n 𝕜)) := by sorry
