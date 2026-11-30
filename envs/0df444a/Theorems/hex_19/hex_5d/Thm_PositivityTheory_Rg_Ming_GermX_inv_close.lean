-- Prove2me | Theorems.hex_19.hex_5d.Thm_PositivityTheory_Rg_Ming_GermX_inv_close
-- name    : PositivityTheory.Rg.Ming.GermX.inv_close
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:00:57.278688+00:00
-- url     : https://prove2.me/theorems/195dfa91-e36c-54e8-a722-2e264ffba624
-- title:
--   Germ X: inv close
-- statement:
--   The Germ X construction uses the inv close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MeasurableSetBallM.lean#L143-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MeasurableSetBallM.lean#L143-L158

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Rg.Ming.GermX.inv_close {N : ℕ} {h : GL (Fin N) k} (hh : h ∈ KO k (Fin N)) {c : kˣ}
    (hc : h.val ∈ ballM c (1 : Matrix (Fin N) (Fin N) k)) : (h⁻¹).val ∈ ballM c (1 : Matrix (Fin N) (Fin N) k) := by sorry
