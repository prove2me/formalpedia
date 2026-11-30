-- Prove2me | Theorems.hex_21.hex_bf.Thm_GlobalTheory_GramChartNear_gw_sub_jd_le
-- name    : GlobalTheory.GramChartNear.gw_sub_jd_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:36:08.978808+00:00
-- url     : https://prove2.me/theorems/21bf2d69-d04d-5530-844f-ace69bad4381
-- title:
--   Gram Chart Near: gw sub jd le
-- statement:
--   The Gram Chart Near construction uses the gw sub jd le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramChartSubFormEntryLe.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramChartSubFormEntryLe.lean#L9-L41

import Mathlib
import Definitions.hex_50.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfI
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.GramChartNear
open scoped Matrix ComplexConjugate

theorem GlobalTheory.GramChartNear.gw_sub_jd_le : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r) (w : ReciprocityTheory.L2DbarEstimates.V (ReciprocityTheory.ChartRestriction.G.AR.Inst.nd X)) (τ : X.Ψ) (a b : Fin r), (r : ℝ) * ‖w‖ ≤ 1 → ‖ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.Gw X w τ a b - ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.Jd X a b‖ ≤ 3 * ‖w‖ := by sorry
