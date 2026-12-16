-- Prove2me | Theorems.hex_2b.hex_7e.Thm_Formalism_MainNotions_G_CmpJ_PCard_noZero_fac
-- name    : Formalism.MainNotions.G.CmpJ.PCard.noZero_fac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:07:05.667615+00:00
-- url     : https://prove2.me/theorems/2b7e147b-64e0-5573-b1c0-65fbd947e502
-- title:
--   PCard: no Zero fac
-- statement:
--   The PCard construction uses the no Zero fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypCard.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypCard.lean#L38-L44

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module
variable {p : ℕ} (G : GAtP p)

theorem Formalism.MainNotions.G.CmpJ.PCard.noZero_fac [IsFractionRing G.O G.Kf] (a : G.comp) : NoZeroSMulDivisors G.O ((G.lev a).funMod G.P.HtupW) := by sorry
