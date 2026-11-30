-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_dens.KA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:08:16.487761+00:00
-- url     : https://prove2.me/submissions/01aa1805-4acb-4ad6-9511-aec348d85276

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
import Theorems.hex_fb.hex_57.Thm_P2M_PositivityTheory_Xgp_sq_dens_PH_refl__b7e7264023ba
import Theorems.hex_f8.hex_52.Thm_PositivityTheory_Xgp_sq_dens_PH_trans
import Theorems.hex_d9.hex_29.Thm_PositivityTheory_Xgp_sq_dens_PH_smul
import Theorems.hex_f4.hex_18.Thm_PositivityTheory_Xgp_sq_dens_PH_sum
import Theorems.hex_b4.hex_0e.Thm_P2M_PositivityTheory_Xgp_sq_dens_PH_congr__115907b9dce7
import Theorems.hex_d4.hex_ae.Thm_PositivityTheory_Xgp_sq_dens_M0
import Theorems.hex_8f.hex_40.Thm_PositivityTheory_Xgp_sq_dens_Ya0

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
variable {d : ℕ} {σ : Type} [Fintype σ] {SY : AnSys (d + 1) σ} {a₀ : σ} {ε : σ → ℤ} (Q : AnSq SY a₀ ε)
namespace PositivityTheory.Xgp.sq_dens
theorem _root_.solution (n : ℕ) (c : σ → ℝ) (hc : c a₀ = 0) {z : Fin (d + 2) → ℂ} (hz : Fin.tail (Fin.tail z) ∈ Q.U n) :
    PH z (fun z' => ∑ o, Q.pull0 c o * (Q.SW.potH o).φ (Q.ΦW n z) (Q.ΦW n z'))
      (fun z' => ∑ a, c a * Q.α n a (Fin.tail (Fin.tail z'))) := by
  refine (PH.sum (f := fun a z' => c a * (Q.SW.potH (some a)).φ (Q.ΦW n z) (Q.ΦW n z'))
    (g := fun a z' => c a * Q.α n a (Fin.tail (Fin.tail z'))) Finset.univ fun a _ => ?_).congr' (fun w => ?_)
    (fun w => rfl)
  · by_cases ha : a = a₀
    · subst ha
      simp only [hc, zero_mul]
      exact PH.refl' _
    · exact ((M0 Q n a hz).trans (Ya0 Q n a ha hz)).smul _
  · rw [Fintype.sum_option]
    simp [AnSq.pull0]
end PositivityTheory.Xgp.sq_dens
