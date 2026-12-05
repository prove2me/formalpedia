-- Prove2me | solution 1 for GlobalTheory.T.unitriangularChart_mem_domain_small_ball
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:26:58.141458+00:00
-- url     : https://prove2.me/submissions/781a1a5c-1c8f-4ca9-97ed-fa21f3642ac0

import Mathlib
import Definitions.hex_58.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitriangularChartMemDomainSmallBall
import Mathlib
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitriangularChartMemDomainSmallBallStatement
import Theorems.hex_3d.hex_fc.Thm_GlobalTheory_ChartDomain_cpt_mem_dom_of_norm_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x : Frame X.Ψ r) (z : ReciprocityTheory.L2DbarEstimates.V (nd X)), IsOrth X x → ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2) → cpt X x z ∈ X.dom := by
  first | exact @GlobalTheory.ChartDomain.cpt_mem_dom_of_norm_le | exact GlobalTheory.ChartDomain.cpt_mem_dom_of_norm_le | (intros; apply GlobalTheory.ChartDomain.cpt_mem_dom_of_norm_le <;> assumption)
