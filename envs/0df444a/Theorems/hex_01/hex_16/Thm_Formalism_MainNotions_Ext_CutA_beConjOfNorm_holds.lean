-- Prove2me | Theorems.hex_01.hex_16.Thm_Formalism_MainNotions_Ext_CutA_beConjOfNorm_holds
-- name    : Formalism.MainNotions.Ext.CutA.beConjOfNorm_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:44:08.981953+00:00
-- url     : https://prove2.me/theorems/0116c4f9-3e25-5e71-b970-1b6594af9bac
-- title:
--   Cut A: be Conj Of Norm holds
-- statement:
--   The Cut A construction uses the be Conj Of Norm holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/BeConjOfNormHolds.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/BeConjOfNormHolds.lean#L20-L22

import Definitions.hex_28.hex_d8.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LevelRestrictionOfGroupLawHolds
import Definitions.hex_16.hex_b8.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_BeConjOfNorm
import Definitions.hex_fb.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SDiffGram
import Definitions.hex_a6.hex_26.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BeConjNorm
import Definitions.hex_e8.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_BeConjOfNormHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3r7

theorem Formalism.MainNotions.Ext.CutA.beConjOfNorm_holds : BeConjOfNorm := by sorry
