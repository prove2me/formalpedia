-- Prove2me | Theorems.hex_37.hex_a6.Thm_PositivityTheory_Rg_Ming_BallA_mem_symm
-- name    : PositivityTheory.Rg.Ming.BallA.mem_symm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:02:00.916205+00:00
-- url     : https://prove2.me/theorems/37a6a702-88da-458c-a1cc-d7e393170190
-- title:
--   Ball A: mem symm
-- statement:
--   The Ball A construction uses the mem symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupport.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupport.lean#L63-L64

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

theorem PositivityTheory.Rg.Ming.BallA.mem_symm {c : kˣ} {x x₀ : Matrix (Fin n) (Fin r) k} (hx : x ∈ ballM c x₀) : x₀ ∈ ballM c x := by sorry
