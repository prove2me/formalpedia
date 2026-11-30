-- Prove2me | Theorems.hex_43.hex_e5.Thm_UpperTheory_V_Lib_Small_isIntegral_of_norm_le
-- name    : UpperTheory.V.Lib.Small.isIntegral_of_norm_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:29:03.638837+00:00
-- url     : https://prove2.me/theorems/43e5b1c7-f634-48af-84a3-68016d87b55a
-- title:
--   Small: is Integral of norm le
-- statement:
--   The Small construction uses the is Integral of norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IntegralityNearIdentity/IsIntegralOfNormLe.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IntegralityNearIdentity/IsIntegralOfNormLe.lean#L25-L26

import Mathlib
import Definitions.hex_39.hex_fc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfCoeff
import Definitions.hex_17.hex_ac.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EigenMem
import Definitions.hex_1d.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProdMulMem
import Definitions.hex_86.hex_97.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralOfNormLe
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_e8.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IntegralityNearIdentity_IsIntegralOfNormLe
import Theorems.hex_c5.hex_0f.Thm_UpperTheory_Reformulated_B_S4_isIntegral_of_norm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Lib UpperTheory.V.Lib.Small

theorem UpperTheory.V.Lib.Small.isIntegral_of_norm_le {l : ℕ} [Fact l.Prime] {z : PadicAlgCl l} (hz : ‖z‖ ≤ 1) : IsIntegral ℤ_[l] z := by sorry
