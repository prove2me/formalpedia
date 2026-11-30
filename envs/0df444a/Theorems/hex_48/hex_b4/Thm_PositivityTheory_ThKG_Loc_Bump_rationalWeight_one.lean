-- Prove2me | Theorems.hex_48.hex_b4.Thm_PositivityTheory_ThKG_Loc_Bump_rationalWeight_one
-- name    : PositivityTheory.ThKG.Loc.Bump.rationalWeight_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T09:04:44.045541+00:00
-- url     : https://prove2.me/theorems/48b4d290-6d27-51d7-8ee1-160c4aa05afc
-- title:
--   Bump: rational Weight one
-- statement:
--   The Bump construction uses the rational Weight one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/IntegrableConjPowGaussian.lean#L119-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/IntegrableConjPowGaussian.lean#L119-L119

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

theorem PositivityTheory.ThKG.Loc.Bump.rationalWeight_one (κ : ι → ℕ) (e : ℕ) : r0 κ e 1 = 1 := by sorry
