-- Prove2me | Theorems.hex_11.hex_16.Thm_Formalism_L2_G_orderOf_zPsi
-- name    : Formalism.L2.G.orderOf_zPsi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:34:17.105731+00:00
-- url     : https://prove2.me/theorems/1116887c-5b00-44b8-922c-e62ab783371d
-- title:
--   G: order Of z Psi
-- statement:
--   The G construction uses the order Of z Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/SecPsiMulPow.lean#L153-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/SecPsiMulPow.lean#L153-L157

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G
open Formalism.FrobeniusOrbits Formalism.BasicNotions

theorem Formalism.L2.G.orderOf_zPsi (φ : Formalism.HC.Frame) (h : φ.MA) : orderOf (zPsi φ h) = orderOf h := by sorry
