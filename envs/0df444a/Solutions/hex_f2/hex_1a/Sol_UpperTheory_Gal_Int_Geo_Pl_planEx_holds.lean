-- Prove2me | solution 1 for UpperTheory.Gal.Int.Geo.Pl.planEx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T06:10:26.101507+00:00
-- url     : https://prove2.me/submissions/1d0e7ddb-46c6-448a-b5a8-0383f8a8ff95

import Definitions.hex_74.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_ExistsUnitaryGroupDatumOfVectorExponentSpectral
import Definitions.hex_72.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CharConjHolds
import Definitions.hex_c4.hex_04.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_SpecTopG
import Definitions.hex_e9.hex_61.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_SpecTopHolds
import Theorems.hex_82.hex_5a.Thm_UpperTheory_Gal_Int_Geo_Pl_specTop_holds
import Theorems.hex_36.hex_82.Thm_UpperTheory_Gal_Int_Geo_Pl_exists_unitaryGroupDatum_of_vector_exponent_spectral
import Theorems.hex_3f.hex_b4.Thm_UpperTheory_Gal_Int_Geo_Pl_expOf_holds
import Theorems.hex_fe.hex_18.Thm_UpperTheory_Gal_Int_Geo_Pl_vecEx_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Geo UpperTheory.Gal.Int.Geo.Pl
namespace UpperTheory.Gal.Int.Geo.Pl
theorem _root_.solution : PlanEx := exists_unitaryGroupDatum_of_vector_exponent_spectral vecEx_holds expOf_holds specTop_holds
end UpperTheory.Gal.Int.Geo.Pl
