-- Prove2me | Theorems.hex_40.hex_10.Thm_PositivityTheory_Rg_Ming_GermX_transport
-- name    : PositivityTheory.Rg.Ming.GermX.transport
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:00:59.800664+00:00
-- url     : https://prove2.me/theorems/40107393-0019-554f-8322-2b85357d02b4
-- title:
--   Germ X: transport
-- statement:
--   The Germ X construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MeasurableSetBallM.lean#L160-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MeasurableSetBallM.lean#L160-L219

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

theorem PositivityTheory.Rg.Ming.GermX.transport {r t : ℕ} {c : kˣ} (hc : valuation k (c : k) < 1) {x : Matrix (Fin (r + t)) (Fin r) k}
    (hx : x ∈ ballM c (GlobalTheory.GodementJacquet.eMat k r t)) :
    ∃ h : GL (Fin (r + t)) k, h ∈ KO k (Fin (r + t)) ∧ h.val ∈ ballM c (1 : Matrix (Fin (r + t)) (Fin (r + t)) k) ∧
      h.val * GlobalTheory.GodementJacquet.eMat k r t = x := by sorry
