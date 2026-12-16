-- Prove2me | solution 1 for GlobalTheory.ShFam.loc_heq_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:32:43.451463+00:00
-- url     : https://prove2.me/submissions/786d5dcb-34a2-472e-ac8c-dedb5ff85a0f

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_dc.hex_95.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PeriodComparisonProvisional
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam
variable {D : D7}
namespace GlobalTheory.ShFam
theorem _root_.solution {P P' : ModuliIntegralCharts.Prov D} (hP : P = P') {d : P.Dat} {d' : P'.Dat} (hd : HEq d d') (p : ℕ) :
    HEq (P.loc d p) (P'.loc d' p) := by
  subst hP; cases hd; rfl
end GlobalTheory.ShFam
