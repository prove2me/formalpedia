-- Prove2me | Theorems.hex_16.hex_9b.Thm_Formalism_L2_G_exists_pow_orbRep
-- name    : Formalism.L2.G.exists_pow_orbRep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:18:04.399915+00:00
-- url     : https://prove2.me/theorems/169bdfbd-975b-519a-81bf-034286671db9
-- title:
--   G: exists pow orb Rep
-- statement:
--   The G construction uses the exists pow orb Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L32-L36

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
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
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
variable {G : Type} [Group G] [Finite G] [OrbSec G] (z : G)

theorem Formalism.L2.G.exists_pow_orbRep (g : G) : ∃ i : ℕ, i < orderOf z ∧ orbRep z (orbOf z g) * z ^ i = g := by sorry
