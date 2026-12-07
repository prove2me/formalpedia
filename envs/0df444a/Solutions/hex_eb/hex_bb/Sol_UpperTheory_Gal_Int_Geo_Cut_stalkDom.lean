-- Prove2me | solution 1 for UpperTheory.Gal.Int.Geo.Cut.stalkDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:01:13.952514+00:00
-- url     : https://prove2.me/submissions/03ac89fc-632d-4851-88cc-6efe40b0f982

import Definitions.hex_3d.hex_06.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularSmooth
import Definitions.hex_36.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_ClopenExtAlt
import Definitions.hex_4d.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_StalkDom
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_97.hex_fb.Thm_GroundTheory_Arith_SchemeCoh_IsRegularLocalRing_isDomain
import Theorems.hex_b6.hex_cf.Thm_GroundTheory_Arith_SchemeCoh_isRegularLocalRing_stalk_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open GlobalTheory.GalV (HTower)
open UpperTheory.Gal.Int.Geo UpperTheory.Gal.Int.Geo.Cut
namespace UpperTheory.Gal.Int.Geo.Cut
theorem _root_.solution :
    UpperTheory.Gal.Int.Geo.Cut.StalkDom := by
  intro O _ _ _ Y p hp y
  haveI : Smooth p := hp
  haveI := GroundTheory.Arith.SchemeCoh.isRegularLocalRing_stalk_of_smooth p y
  exact GroundTheory.Arith.SchemeCoh.IsRegularLocalRing.isDomain
end UpperTheory.Gal.Int.Geo.Cut
