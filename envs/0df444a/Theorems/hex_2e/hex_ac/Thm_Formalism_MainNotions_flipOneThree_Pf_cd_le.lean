-- Prove2me | Theorems.hex_2e.hex_ac.Thm_Formalism_MainNotions_flipOneThree_Pf_cd_le
-- name    : Formalism.MainNotions.flipOneThree.Pf.cd_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:58:33.164509+00:00
-- url     : https://prove2.me/theorems/2eacbefc-b8d2-5f23-8d9b-4fa88c6cfd1d
-- title:
--   Pf: cd le
-- statement:
--   The Pf construction uses the cd le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/OddTops.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/OddTops.lean#L36-L38

import Definitions.hex_8b.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SegStartSpec
import Definitions.hex_8d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OddTops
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

theorem Formalism.MainNotions.flipOneThree.Pf.cd_le {n a b : ℕ} (hb : b < n) (hab : a ≤ b) : (b + n - a) % n = b - a := by sorry
