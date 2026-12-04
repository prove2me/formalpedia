-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.splitZeroG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:31:50.861149+00:00
-- url     : https://prove2.me/submissions/78db407c-53a2-4ff0-b3c6-ba3ffa6ce567

import Definitions.hex_e8.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_BeConjOfNormHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_16.hex_dd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitZeroG
import Definitions.hex_0b.hex_45.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglTriFactor
import Definitions.hex_e7.hex_75.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglChordFactor
import Definitions.hex_fd.hex_a2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CubicExponentialFactor
import Definitions.hex_45.hex_89.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhiCubeOfFactor
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Theorems.hex_e8.hex_ab.Thm_Formalism_MainNotions_Ext_CutA_l0
import Theorems.hex_25.hex_b3.Thm_Formalism_MainNotions_Ext_CutA_ph0
import Theorems.hex_6f.hex_30.Thm_split_zero_g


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
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution : SplitZeroG := by
  intro p _ g S hOk hp hsw hint hadd hC hbi hm1 hex
  exact split_zero_g p g.l g.ex g.ph (l0 g) hOk.2.2.1 hOk.2.2.2 (ph0 g) S hp hsw hint hadd hC hbi hm1 hex
end Formalism.MainNotions.Ext.CutA
