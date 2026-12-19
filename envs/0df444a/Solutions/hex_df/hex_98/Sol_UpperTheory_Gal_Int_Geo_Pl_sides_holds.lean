-- Prove2me | solution 1 for UpperTheory.Gal.Int.Geo.Pl.sides_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:29:13.005092+00:00
-- url     : https://prove2.me/submissions/4a462453-cb86-4aa1-834c-8e3e63c25e2a

import Mathlib
import Definitions.hex_d1.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_ExistsAuxiliaryPrime
import Definitions.hex_02.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PCjMem
import Definitions.hex_cf.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PDiscInt
import Definitions.hex_99.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PBarAdj
import Definitions.hex_12.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_MemIffDvd
import Definitions.hex_53.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PSides
import Definitions.hex_9d.hex_15.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_PDatEx
import Theorems.hex_2a.hex_1d.Thm_UpperTheory_Gal_G1_RootAt_holds
import Theorems.hex_cf.hex_0c.Thm_UpperTheory_Gal_G1_pBarAdj
import Theorems.hex_1e.hex_14.Thm_UpperTheory_Gal_G1_pCjMem
import Theorems.hex_bb.hex_d1.Thm_UpperTheory_Gal_G1_pDiscInt
import Theorems.hex_c7.hex_2b.Thm_UpperTheory_Gal_G1_pKeyK
import Theorems.hex_1c.hex_9a.Thm_UpperTheory_Gal_G1_pSides
import Theorems.hex_39.hex_e1.Thm_UpperTheory_Reformulated_B_Qk39_pDiscInt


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
theorem _root_.solution : Sides := pSides pCjMem (pBarAdj pDiscInt) (pKeyK pDiscInt) RootAt_holds
end UpperTheory.Gal.Int.Geo.Pl
