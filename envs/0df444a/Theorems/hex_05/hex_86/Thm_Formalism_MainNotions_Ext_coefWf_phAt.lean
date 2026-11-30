-- Prove2me | Theorems.hex_05.hex_86.Thm_Formalism_MainNotions_Ext_coefWf_phAt
-- name    : Formalism.MainNotions.Ext.coefWf_phAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:31:03.717596+00:00
-- url     : https://prove2.me/theorems/058694b6-9508-5590-8053-366ddab96bae
-- title:
--   Ext: coef Wf ph At
-- statement:
--   The Ext construction uses the coef Wf ph At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/CoefWfPhAt.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/CoefWfPhAt.lean#L28-L30

import Definitions.hex_95.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AddPtW
import Definitions.hex_88.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWOfOkp
import Definitions.hex_87.hex_35.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ReadWHolds
import Definitions.hex_5c.hex_d2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfPhAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.MainNotions.Ext.coefWf_phAt (g : G1 p) (hph : CoefWf g.ph) {σ : Type} {a : MvPowerSeries σ ℂ_[p]} (ha : PtW a) : CoefWf (g.phAt a) := by sorry
