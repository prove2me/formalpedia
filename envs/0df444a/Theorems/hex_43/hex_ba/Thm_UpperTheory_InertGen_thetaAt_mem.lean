-- Prove2me | Theorems.hex_43.hex_ba.Thm_UpperTheory_InertGen_thetaAt_mem
-- name    : UpperTheory.InertGen.thetaAt_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:10:09.398627+00:00
-- url     : https://prove2.me/theorems/43ba9ff2-69f1-5b28-82af-a8388cf0176d
-- title:
--   Inert Gen: theta At mem
-- statement:
--   The Inert Gen construction uses the theta At mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L71-L72

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {φ : Frame} (H : HostRaw φ)

theorem UpperTheory.InertGen.thetaAt_mem (l : ℕ) : thetaAt H l ∈ inertField H l := by sorry
