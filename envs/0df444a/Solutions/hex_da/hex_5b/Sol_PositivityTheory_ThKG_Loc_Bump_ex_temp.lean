-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.ex_temp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:50:36.586504+00:00
-- url     : https://prove2.me/submissions/111b7096-a597-4c80-a4c4-d1aaa897b943

import Definitions.hex_53.hex_79.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ExistsDensity
import Definitions.hex_10.hex_db.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_DenseC
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_c4.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictIrr
import Theorems.hex_f3.hex_9f.Thm_GlobalTheory_CompanionTheory_AdelicHeis_temperate_exp_I


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open MeasureTheory Filter Topology Set
open scoped SchwartzMap RealInnerProductSpace ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (L : V →L[ℝ] ℝ) : (ex L).HasTemperateGrowth :=
  GlobalTheory.CompanionTheory.AdelicHeis.temperate_exp_I.comp L.hasTemperateGrowth
end PositivityTheory.ThKG.Loc.Bump
