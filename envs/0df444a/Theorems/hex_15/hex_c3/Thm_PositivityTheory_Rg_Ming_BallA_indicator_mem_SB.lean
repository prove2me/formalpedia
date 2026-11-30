-- Prove2me | Theorems.hex_15.hex_c3.Thm_PositivityTheory_Rg_Ming_BallA_indicator_mem_SB
-- name    : PositivityTheory.Rg.Ming.BallA.indicator_mem_SB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:01:02.610872+00:00
-- url     : https://prove2.me/theorems/15c34431-ffdd-5339-844d-d7c231f2bcea
-- title:
--   Ball A: indicator mem SB
-- statement:
--   The Ball A construction uses the indicator mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupport.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupport.lean#L87-L98

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_SplitWeil_Model_indicator_mem_SB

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

theorem PositivityTheory.Rg.Ming.BallA.indicator_mem_SB (c : kˣ) (x₀ : Matrix (Fin n) (Fin r) k) :
    (ballM c x₀).indicator (fun _ => (1 : ℂ)) ∈ SB (Matrix (Fin n) (Fin r) k) := by sorry
