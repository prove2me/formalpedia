-- Prove2me | Theorems.hex_03.hex_dc.Thm_UpperTheory_V_AlgebraTools_supportDim_le_of_finite
-- name    : UpperTheory.V.AlgebraTools.supportDim_le_of_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:23.776768+00:00
-- url     : https://prove2.me/theorems/03dc0e7b-1d6f-48ac-9597-ebcf69dcc012
-- title:
--   Algebra Tools: support Dim le of finite
-- statement:
--   The Algebra Tools construction uses the support Dim le of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDimFin.lean#L6-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDimFin.lean#L6-L32

import Mathlib
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_9d.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDimFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.V.AlgebraTools.supportDim_le_of_finite :
    ∀ (L B : Type) [CommRing L] [IsNoetherianRing L] [CommRing B] [Algebra L B] (N : Type) [AddCommGroup N] [Module B N]
      [Module L N] [IsScalarTower L B N] [Module.Finite L N], Module.supportDim B N ≤ ringKrullDim L := by sorry
