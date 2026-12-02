-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.TB.SCPf.scaled_connection_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:39:05.887165+00:00
-- url     : https://prove2.me/submissions/fecfd5ab-fa26-4722-9c15-8ef44a0df72f

import Definitions.hex_1c.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_GermSCCols
import Definitions.hex_a5.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SCMain
import Definitions.hex_06.hex_64.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProdMemPow
import Definitions.hex_35.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SCCols
import Theorems.hex_d0.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_TB_SCPf_scCols_of
import Theorems.hex_b8.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_TB_SCPf_sc_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.SCPf
namespace ReciprocityTheory.ChartRestriction.G.TB.SCPf
theorem _root_.solution (hN1 : ConnectionIntegrality) (hN2 : ConnectionCommutator) (hN3 : ConnectionKillsSeries) : SCColsSt :=
  scCols_of (sc_of hN1 hN2 hN3)
end ReciprocityTheory.ChartRestriction.G.TB.SCPf
