-- Prove2me | solution 1 for PositivityTheory.Xgp.per_point.levi_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:14:28.44993+00:00
-- url     : https://prove2.me/submissions/7a7ad08c-2198-49f6-bb00-ed75ab2f17c7

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_8b.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeviDiagonalOfIsPeriodChart
import Definitions.hex_e9.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityDiagonalLeviStatement
import Definitions.hex_74.hex_4d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerPoint
import Theorems.hex_53.hex_37.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_add
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_point
namespace PositivityTheory.Xgp.per_point
theorem _root_.solution {e : ℕ} {σ : Type} (s : Finset σ) (c : σ → ℝ) (f : σ → (Fin e → ℂ) → ℝ) (z : Fin e → ℂ)
    (hf : ∀ a, ContDiffAt ℝ 2 (f a) z) :
    ContDiffAt ℝ 2 (fun y => ∑ a ∈ s, c a * f a y) z ∧
      ∀ w, levi (fun y => ∑ a ∈ s, c a * f a y) z w = ∑ a ∈ s, c a * levi (f a) z w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using contDiffAt_const, fun w => by simp [levi]⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine ⟨(contDiffAt_const.mul (hf a)).add ih.1, fun w => ?_⟩
    have h := levi_add_smul (c a) ih.1 (hf a) w
    rw [ih.2] at h
    simp only [add_comm (c a * _)]
    exact h
end PositivityTheory.Xgp.per_point
