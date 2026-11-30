-- Prove2me | Theorems.hex_34.hex_5e.Thm_PositivityTheory_Rg_Ming_UniqX_isOpen_valSet
-- name    : PositivityTheory.Rg.Ming.UniqX.isOpen_valSet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:01:23.934765+00:00
-- url     : https://prove2.me/theorems/345eca6e-e00c-5148-b3d9-9bf85c20834c
-- title:
--   Uniq X: is Open val Set
-- statement:
--   The Uniq X construction uses the is Open val Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/GermUnique.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/GermUnique.lean#L23-L25

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_ba.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_GermUnique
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
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.UniqX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Rg.Ming.UniqX.isOpen_valSet (a : k) (c : kˣ) : IsOpen {y : k | valuation k (y - a) ≤ valuation k (c : k)} := by sorry
