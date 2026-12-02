-- Prove2me | solution 1 for PositivityTheory.Xgn.RealisationRoots.triv_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:06:59.047163+00:00
-- url     : https://prove2.me/submissions/c2270119-c08b-40fd-86c3-96a743b67323

import Mathlib
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_4a.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_RootOfRealisationTelescoping
import Theorems.hex_74.hex_e5.Thm_PositivityTheory_Xgn_RealisationRoots_add_update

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
theorem _root_.solution (hE : ResExistsStatement) {e : ℕ} (R : AnLogRes P J e) (hP : IsArithVar P (e + 1))
    {L : Fin e → HermLine ι} (hL : ∀ j, IsSmoothHerm (L j)) (j : Fin e) {G : HermLine ι}
    (hG : IsSmoothHerm G) (h0 : G.a = 0) :
    ptsIntegral P (pot (Function.update L j (GlobalTheory.CompanionTheory.Ar.Top.trivLine ι))) (fun z => Real.log (G.h z)) = 0 := by
  have hs : IsSmoothHerm (GlobalTheory.CompanionTheory.Ar.Top.trivLine ι) := contDiffOn_const
  have := add_update hE R hP hL j hs hs hs hG h0 fun z _ => mul_one _
  linarith
end PositivityTheory.Xgn.RealisationRoots
