-- Prove2me | solution 1 for GlobalTheory.MixHt.arCalc_of_principalisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T17:48:23.212974+00:00
-- url     : https://prove2.me/submissions/e6442e7a-5669-4220-8cb4-41f47808ad45

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_39.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchLogNormChernIntegrableOfPrincipalisationStatement
import Definitions.hex_4c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchLogNormReciprocityOfPrincipalisationStatement
import Definitions.hex_a4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionCalculusCycleHeightsOfAnalyticStatement
import Definitions.hex_fa.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArCalcOfPrincipalisation
import Theorems.hex_68.hex_7f.Thm_GlobalTheory_T_archLogNormChernIntegrable_of_principalisation
import Theorems.hex_31.hex_db.Thm_GlobalTheory_T_archLogNormReciprocity_of_principalisation
import Theorems.hex_4f.hex_d5.Thm_GlobalTheory_T_arithIntersectionCalculus_cycleHeights_of_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
namespace GlobalTheory.MixHt
theorem _root_.solution :
    GlobalTheory.Published.Principalisation → GlobalTheory.Published.ArCalc := fun h =>
  (GlobalTheory.T.arithIntersectionCalculus_cycleHeights_of_analytic (GlobalTheory.T.archLogNormChernIntegrable_of_principalisation h) (GlobalTheory.T.archLogNormReciprocity_of_principalisation h)).1
end GlobalTheory.MixHt
