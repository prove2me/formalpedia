-- Prove2me | solution 2 for GlobalTheory.T.exists_thetaGenerator_reading_ne_zero_all_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:01:41.777728+00:00
-- url     : https://prove2.me/submissions/7c5816d3-0922-4f31-a7b9-3a97f04e2e6f

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGeneratorReadingNeZeroAllFrames
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGeneratorReadingNeZeroAllFramesStatement
import Theorems.hex_bb.hex_7f.Thm_GlobalTheory_RunIn_exists_theta_ne_zero_record


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.RunIn
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) (w : WeightFamilies.Wt D j), D.R.r ≤ w.n → 3 * WeightAlgebra.DF w + 2 ≤ T.Q.l.M → ∀ (σ : T.Q.c.F →+* ℂ), GoodEmb T.Q.c σ → ∀ k, ∀ x ∈ ((T.U j σ).X k).dom, ∃ f ∈ T.th j w, rdU (T.U j σ) f k x ≠ 0 := by
  first | exact @GlobalTheory.RunIn.exists_theta_ne_zero_record | exact GlobalTheory.RunIn.exists_theta_ne_zero_record | (intros; apply GlobalTheory.RunIn.exists_theta_ne_zero_record <;> assumption)
end _root_.GlobalTheory.T
