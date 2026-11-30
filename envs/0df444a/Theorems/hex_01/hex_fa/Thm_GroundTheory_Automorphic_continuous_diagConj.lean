-- Prove2me | Theorems.hex_01.hex_fa.Thm_GroundTheory_Automorphic_continuous_diagConj
-- name    : GroundTheory.Automorphic.continuous_diagConj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:34.95415+00:00
-- url     : https://prove2.me/theorems/01fab0d4-3e99-58d9-b8a2-cfe8d87ff337
-- title:
--   Automorphic: continuous diag Conj
-- statement:
--   The Automorphic construction uses the continuous diag Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaUnipotentHaar.lean#L265-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaUnipotentHaar.lean#L265-L267

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [MeasurableSpace (GL n 𝕜)] [BorelSpace (GL n 𝕜)]

theorem GroundTheory.Automorphic.continuous_diagConj (a : diagPosSubgroup n 𝕜) :
    Continuous (diagConj a) := by sorry
