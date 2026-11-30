-- Prove2me | Theorems.hex_23.hex_2d.Thm_GroundTheory_Automorphic_iwasawaDelta_diagUnipotentMul
-- name    : GroundTheory.Automorphic.iwasawaDelta_diagUnipotentMul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:45:27.756188+00:00
-- url     : https://prove2.me/theorems/232d4efa-2d69-5f78-943c-0f888ecfd4a0
-- title:
--   Automorphic: iwasawa Delta diag Unipotent Mul
-- statement:
--   The Automorphic construction uses the iwasawa Delta diag Unipotent Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L450-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L450-L458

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

theorem GroundTheory.Automorphic.iwasawaDelta_diagUnipotentMul [WellFoundedLT n] [LocallyFiniteOrderBot n]
    (p : diagPosSubgroup n 𝕜 × upperUnipotentSubgroup n 𝕜) :
    iwasawaDelta ((diagUnipotentMul p : upperPosSubgroup n 𝕜) : GL n 𝕜) =
      iwasawaDelta (p.1 : GL n 𝕜) := by sorry
