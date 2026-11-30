-- Prove2me | Theorems.hex_07.hex_70.Thm_Formalism_MainNotions_flipOneThree_Pf_posAdd_cdist
-- name    : Formalism.MainNotions.flipOneThree.Pf.posAdd_cdist
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:03:45.211098+00:00
-- url     : https://prove2.me/theorems/07704466-5535-505c-a2eb-8a0c0fb86e68
-- title:
--   Pf: pos Add cdist
-- statement:
--   The Pf construction uses the pos Add cdist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SegStartSpec.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SegStartSpec.lean#L9-L16

import Definitions.hex_a4.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InitialLevelFormula
import Definitions.hex_8b.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SegStartSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.posAdd_cdist {n' : ℕ} (x y : Fin n') : posAdd x (cdist x y) = y := by sorry
