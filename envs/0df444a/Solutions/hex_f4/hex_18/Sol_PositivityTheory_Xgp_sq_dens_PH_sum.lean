-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_dens.PH.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:59:22.45212+00:00
-- url     : https://prove2.me/submissions/820d72c0-e195-407d-a01e-6984cab64ac0

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
import Theorems.hex_fb.hex_57.Thm_P2M_PositivityTheory_Xgp_sq_dens_PH_refl__b7e7264023ba
import Theorems.hex_80.hex_0b.Thm_PositivityTheory_Xgp_sq_dens_PH_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_dens
open scoped ComplexOrder ContDiff
open PositivityTheory.Xgp.sq_dens.PH
variable {D : ℕ} {z : Fin D → ℂ}
namespace PositivityTheory.Xgp.sq_dens.PH
theorem _root_.solution {ι : Type*} (s : Finset ι) {f g : ι → (Fin D → ℂ) → ℝ} (h : ∀ i ∈ s, PH z (f i) (g i)) :
    PH z (fun w => ∑ i ∈ s, f i w) (fun w => ∑ i ∈ s, g i w) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact refl' _
  · intro a s ha ih h
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end PositivityTheory.Xgp.sq_dens.PH
