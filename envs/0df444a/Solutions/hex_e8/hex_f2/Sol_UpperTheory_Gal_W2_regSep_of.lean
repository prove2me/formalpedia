-- Prove2me | solution 1 for UpperTheory.Gal.W2.regSep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:50:19.272943+00:00
-- url     : https://prove2.me/submissions/235e702b-4cce-4f02-803b-742be11de50c

import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyOfRegAfOfFixL
import Definitions.hex_36.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PRegSep
import Theorems.hex_4e.hex_6d.Thm_GlobalTheory_LKCx_minpoly_of_regAf_of_fixL
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open UpperTheory.Gal.W2
namespace UpperTheory.Gal.W2
theorem _root_.solution :
    UpperTheory.Gal.W2.RegSep := by
  intro p _ D G L v hv B a y hfix hreg
  exact GlobalTheory.LKCx.minpoly_of_regAf_of_fixL p G v hv B.β B.sym B.trivR _ _
    B.trivAf.choose_spec.choose_spec y a.1.1 a.2 hfix hreg
end UpperTheory.Gal.W2
