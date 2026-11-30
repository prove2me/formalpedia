-- Prove2me | Theorems.hex_38.hex_3b.Thm_PositivityTheory_Rg_Ming_BallA_ballM_mono
-- name    : PositivityTheory.Rg.Ming.BallA.ballM_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:01:04.515392+00:00
-- url     : https://prove2.me/theorems/383b3b4a-86c5-55ca-bda2-39f843b133eb
-- title:
--   Ball A: ball M mono
-- statement:
--   The Ball A construction uses the ball M mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupport.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupport.lean#L47-L48

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.BallA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}

theorem PositivityTheory.Rg.Ming.BallA.ballM_mono {c c' : kˣ} (h : valuation k (c : k) ≤ valuation k (c' : k)) (x : Matrix (Fin n) (Fin r) k) :
    ballM c x ⊆ ballM c' x := by sorry
