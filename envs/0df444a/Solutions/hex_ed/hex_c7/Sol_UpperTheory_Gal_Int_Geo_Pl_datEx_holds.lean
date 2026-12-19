-- Prove2me | solution 1 for UpperTheory.Gal.Int.Geo.Pl.datEx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:33:37.132629+00:00
-- url     : https://prove2.me/submissions/2efc71eb-4517-4027-9e58-2221f629fe68

import Mathlib
import Definitions.hex_d1.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_ExistsAuxiliaryPrime
import Definitions.hex_02.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PCjMem
import Definitions.hex_cf.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PDiscInt
import Definitions.hex_99.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PBarAdj
import Definitions.hex_12.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_MemIffDvd
import Definitions.hex_53.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PSides
import Definitions.hex_9d.hex_15.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_PDatEx
import Theorems.hex_dd.hex_a7.Thm_UpperTheory_Gal_G1_ArithK_holds
import Theorems.hex_89.hex_fc.Thm_UpperTheory_Gal_G1_ScOf_holds
import Theorems.hex_a9.hex_db.Thm_UpperTheory_Gal_G1_datEx_of
import Theorems.hex_ef.hex_9c.Thm_UpperTheory_Gal_G1_exists_auxiliary_prime
import Theorems.hex_83.hex_80.Thm_UpperTheory_Gal_W2_Seed_PerfCof_holds
import Theorems.hex_39.hex_0a.Thm_UpperTheory_Gal_W2_Seed_SetupEx_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Gal.W2.Seed UpperTheory.Gal.G1
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Geo UpperTheory.Gal.Int.Geo.Pl
namespace UpperTheory.Gal.Int.Geo.Pl
theorem _root_.solution : DatEx := datEx_of exists_auxiliary_prime ArithK_holds SetupEx_holds ScOf_holds PerfCof_holds
end UpperTheory.Gal.Int.Geo.Pl
