-- Prove2me | solution 1 for PositivityTheory.Xgn.RealisationRoots.continuous_log_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:30:55.960496+00:00
-- url     : https://prove2.me/submissions/7ce977f4-10b3-4cd8-9e1a-d43ab7aaf543

import Mathlib
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_4a.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_RootOfRealisationTelescoping
import Theorems.hex_30.hex_85.Thm_PositivityTheory_Xgn_RealisationRoots_h_inv_of_deg
import Theorems.hex_83.hex_81.Thm_PositivityTheory_Xgn_RealisationRoots_smooth_log
import Theorems.hex_24.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_Geo_continuousOn_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.RealisationRoots
open ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)}
namespace PositivityTheory.Xgn.RealisationRoots
theorem _root_.solution {e : ℕ} (R : AnLogRes P J e) {G : HermLine ι} (hG : IsSmoothHerm G) (h0 : G.a = 0) :
    Continuous fun x => Real.log (G.h (R.lift x x)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 : ContinuousOn (fun y => Real.log (G.h (R.lift x y))) (R.U x) :=
    (smooth_log hG).continuousOn.comp (continuousOn_pi.2 fun p => continuousOn_lift R x p)
      fun y hy => (R.mem x y hy).1
  have hn : R.U x ∈ 𝓝 x := (R.isOpen_U x).mem_nhds (R.mem_U x)
  refine (h1.continuousAt hn).congr ?_
  filter_upwards [hn] with y hy
  obtain ⟨c, hc, hcz⟩ := R.compat x y y ⟨hy, R.mem_U y⟩
  rw [hcz, h_inv_of_deg h0 c _ hc]
end PositivityTheory.Xgn.RealisationRoots
