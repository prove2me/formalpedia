-- Prove2me | Theorems.hex_03.hex_b8.Thm_Formalism_L2_G_posG_apply
-- name    : Formalism.L2.G.posG_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:26:22.973534+00:00
-- url     : https://prove2.me/theorems/03b85e13-2ed8-4652-8ed6-6921667ae184
-- title:
--   G: pos G apply
-- statement:
--   The G construction uses the pos G apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/SecPsiMulPow.lean#L66-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/SecPsiMulPow.lean#L66-L66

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
variable {G : Type} [Group G] [Finite G] [OrbSec G] (z : G)

theorem Formalism.L2.G.posG_apply (v : Fin (nOrb z)) (s : Fin (orderOf z)) : posG z ⟨v, s⟩ = orbRep z v * z ^ (s : ℕ) := by sorry
