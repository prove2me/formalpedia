-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_ArchWhittakerC_isSmC_d_C_a343e344bb92
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:43:24.765755+00:00
-- url     : https://prove2.me/submissions/1442ab77-43a7-467d-b043-99a78d32ed5f

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_17.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsSmCCre
import Theorems.hex_22.hex_fc.Thm_GroundTheory_Automorphic_ArchWhittakerC_hGL2C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open Matrix Complex
open scoped Matrix.Norms.L2Operator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep GL2C H)
namespace GroundTheory.Automorphic.ArchWhittakerC
theorem _root_.solution {v : H} (hv : IsSmC σ v) (X : gl2C) : IsSmC σ (dπC σ X v) :=
  hGL2C.isSmoothVector_derivOp (πC σ) hv X
end GroundTheory.Automorphic.ArchWhittakerC
