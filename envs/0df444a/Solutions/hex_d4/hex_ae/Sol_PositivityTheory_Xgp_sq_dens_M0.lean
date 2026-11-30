-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_dens.M0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:20:16.128352+00:00
-- url     : https://prove2.me/submissions/d6dc5a88-c38b-4dcc-be0f-7634d9c25542

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
import Theorems.hex_75.hex_6c.Thm_PositivityTheory_Xgp_sq_dens_holo_comp
import Theorems.hex_f3.hex_0f.Thm_P2M_PositivityTheory_Xgp_sq_dens_potH___ef4a34193d54
import Theorems.hex_7d.hex_5e.Thm_P2M_PositivityTheory_Xgp_sq_dens_lin__0_97d9cf1d0921
import Theorems.hex_4f.hex_ec.Thm_PositivityTheory_Xgp_sq_dens_ev_U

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
theorem _root_.solution (n : ℕ) (a : σ) {z : Fin (d + 2) → ℂ} (hz : Fin.tail (Fin.tail z) ∈ Q.U n) :
    PH z (fun z' => (Q.SW.potH (some a)).φ (Q.ΦW n z) (Q.ΦW n z'))
      (fun z' => (SY.potH a).φ (Q.ΦY n (lin (τ0 d) z)) (Q.ΦY n (lin (τ0 d) z'))) := by
  obtain ⟨V, hVo, hxV, G, hG, hid⟩ := Q.th0 a (Q.ΦW n z) (Set.mem_univ _)
  refine ⟨fun w => G (Q.ΦW n w), holo_comp Q.SW.A hG (Q.coverW.1 n) hz hxV, ?_⟩
  have hcont : ContinuousAt (Q.ΦW n) z := (Q.coverW.1 n).2.1.continuousAt (((Q.coverW.1 n).1).mem_nhds hz)
  filter_upwards [hcont.preimage_mem_nhds (hVo.mem_nhds hxV), ev_U Q n hz] with z' h1 h2
  have e1 := hid _ h1
  have e2 := Q.first_projection_chart_compat n z hz
  have e3 := Q.first_projection_chart_compat n z' h2
  change (Q.SW.th (some a)).φ (Q.ΦW n z) (Q.ΦW n z') - (SY.th a).φ (Q.q 0 (Q.ΦW n z)) (Q.q 0 (Q.ΦW n z')) = _ at e1
  rw [e2, e3] at e1
  rw [potH_φ, potH_φ, Q.ph0 a, Function.comp_apply, e3, lin_τ0, lin_τ0]
  linarith
end PositivityTheory.Xgp.sq_dens
