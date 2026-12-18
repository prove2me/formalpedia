-- Prove2me | solution 1 for GlobalTheory.T.isForm_evalRealPoly_chernForms_flaggedMetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:22:21.29437+00:00
-- url     : https://prove2.me/submissions/b9fecb11-cd01-4251-b1ed-14a004247ed7

import Mathlib
import Definitions.hex_18.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormEvalRealPolyChernFormsFlaggedMetric
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormEvalRealPolyChernFormsFlaggedMetricStatement
import Theorems.hex_11.hex_4d.Thm_GlobalTheory_ChernCalc_isForm_evalF_chernF
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_Reg_atlas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X : Var F) (ι : Type) [Finite ι] (m k : ι → ℕ) (E : Fr (ratOf X) m k) (H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ), IsMetricFr E H → ∀ R : MvPolynomial (ι × ℕ) ℝ, (atlas X σ).IsForm (evalF (atlas X σ) (chernF E H) R) := by
  first | exact @GlobalTheory.ChernCalc.isForm_evalF_chernF | exact GlobalTheory.ChernCalc.isForm_evalF_chernF | (intros; apply GlobalTheory.ChernCalc.isForm_evalF_chernF <;> assumption)
end _root_.GlobalTheory.T
