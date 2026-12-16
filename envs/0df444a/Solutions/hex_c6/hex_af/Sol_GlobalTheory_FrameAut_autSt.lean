-- Prove2me | solution 1 for GlobalTheory.FrameAut.autSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:30:47.834234+00:00
-- url     : https://prove2.me/submissions/f53315f1-79a5-457f-9c60-854f369c96de

import Mathlib
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_ef.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceBlockDecompositionStatement
import Definitions.hex_d4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceFiniteSetStatement
import Definitions.hex_69.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceBlockBoundStatement
import Definitions.hex_78.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSatakeSphericalVectorDefiniteUnitaryStatement
import Definitions.hex_39.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlacePrimeLocal
import Definitions.hex_19.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphyFromSmallExponent
import Theorems.hex_c9.hex_c6.Thm_GlobalTheory_FrameAut_autSt_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e7.hex_eb.Thm_GlobalTheory_T_exists_satake_sphericalVector_definiteUnitary
import Theorems.hex_ed.hex_c1.Thm_GlobalTheory_T_small_place_block_bound
import Theorems.hex_46.hex_b5.Thm_GlobalTheory_T_small_place_block_decomposition
import Theorems.hex_ad.hex_8e.Thm_GlobalTheory_T_small_place_finite_set
import Theorems.hex_75.hex_e3.Thm_GlobalTheory_T_small_place_prime_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn
open Formalism.CohomologicalDescent.LogSmallConstantBounds (Par)
open Formalism.CohomologicalDescent.ShortWeightBounds (Wts)
open GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.FrameAut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameAut
namespace GlobalTheory.FrameAut
theorem _root_.solution : GlobalTheory.ExpTie.SmallSt → AutSt :=
  autSt_of GlobalTheory.T.small_place_block_decomposition GlobalTheory.T.small_place_finite_set GlobalTheory.T.small_place_block_bound GlobalTheory.T.exists_satake_sphericalVector_definiteUnitary GlobalTheory.T.small_place_prime_local
end GlobalTheory.FrameAut
