-- Prove2me | Theorems.hex_2f.hex_ed.Thm_PositivityTheory_ThKG_Loc_Bump_pr_comm
-- name    : PositivityTheory.ThKG.Loc.Bump.pr_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T09:04:31.511982+00:00
-- url     : https://prove2.me/theorems/2fed1bb7-a99a-4098-9e28-839409323b24
-- title:
--   Bump: pr comm
-- statement:
--   The Bump construction uses the pr comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/IntegrableConjPowGaussian.lean#L82-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/IntegrableConjPowGaussian.lean#L82-L82

import Definitions.hex_53.hex_79.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ExistsDensity
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_11.hex_d1.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_IntegrableConjPowGaussian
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
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι]

theorem PositivityTheory.ThKG.Loc.Bump.pr_comm (x y : ι → ℂ) : pr x y = pr y x := by sorry
