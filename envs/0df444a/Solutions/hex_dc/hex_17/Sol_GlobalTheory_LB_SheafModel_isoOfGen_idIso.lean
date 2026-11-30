-- Prove2me | solution 1 for GlobalTheory.LB.SheafModel.isoOfGen_idIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:41:35.314515+00:00
-- url     : https://prove2.me/submissions/0d76c125-0f93-4ad8-acbb-17fe166b70f7

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Theorems.hex_b6.hex_d3.Thm_GlobalTheory_LB_coord_isoOfGen_hom_app
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_87.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_idIso_isGen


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.LB GlobalTheory.LB.SheafModel
variable {X : Scheme.{0}} {L : LB X}
namespace GlobalTheory.LB.SheafModel
theorem _root_.solution (hL : L.IsLB) :
    (isoOfGen hL hL (idIso L) (idIso_isGen hL)).hom = 𝟙 (toMod L) := by
  ext V s : 3
  refine sec_ext_of_cover hL.cover fun p q => ?_
  rw [coord_isoOfGen_hom_app hL hL _ _ s p q _ (inf_le_inf_right _ inf_le_left)
    (inf_le_inf_right _ inf_le_right)]
  exact (coord_rel s p q _ _ _).symm
end GlobalTheory.LB.SheafModel
