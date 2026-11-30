-- Prove2me | Theorems.hex_3a.hex_4a.Thm_PositivityTheory_Rg_Ming_BallA_exists_small
-- name    : PositivityTheory.Rg.Ming.BallA.exists_small
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:01:40.822134+00:00
-- url     : https://prove2.me/theorems/3a4a6b27-c715-4c35-a272-eadddab85eab
-- title:
--   Ball A: exists small
-- statement:
--   The Ball A construction uses the exists small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupport.lean#L145-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupport.lean#L145-L166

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

theorem PositivityTheory.Rg.Ming.BallA.exists_small (a : k) {t : Set k} (ht : t ∈ nhds a) :
    ∃ c : kˣ, valuation k (c : k) < 1 ∧ {y : k | valuation k (y - a) ≤ valuation k (c : k)} ⊆ t := by sorry
