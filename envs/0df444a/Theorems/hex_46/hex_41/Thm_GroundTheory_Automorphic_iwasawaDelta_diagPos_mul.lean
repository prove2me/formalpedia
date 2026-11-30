-- Prove2me | Theorems.hex_46.hex_41.Thm_GroundTheory_Automorphic_iwasawaDelta_diagPos_mul
-- name    : GroundTheory.Automorphic.iwasawaDelta_diagPos_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:42:57.489042+00:00
-- url     : https://prove2.me/theorems/4641938f-cd0e-5745-9dd4-4aa81f74de61
-- title:
--   Automorphic: iwasawa Delta diag Pos mul
-- statement:
--   The Automorphic construction uses the iwasawa Delta diag Pos mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L87-L91

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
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

theorem GroundTheory.Automorphic.iwasawaDelta_diagPos_mul (a b : diagPosSubgroup n 𝕜) :
    iwasawaDelta ((a * b : diagPosSubgroup n 𝕜) : GL n 𝕜) =
      iwasawaDelta (a : GL n 𝕜) * iwasawaDelta (b : GL n 𝕜) := by sorry
