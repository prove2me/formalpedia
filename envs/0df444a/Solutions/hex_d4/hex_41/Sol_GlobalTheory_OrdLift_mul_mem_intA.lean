-- Prove2me | solution 1 for GlobalTheory.OrdLift.mul_mem_intA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:29:03.143877+00:00
-- url     : https://prove2.me/submissions/6a0bf10f-9600-446f-9674-df132421583a

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_0c.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulMemIntA
import Definitions.hex_42.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderCompletionSurjectiveFromIntegralAdeles
import Theorems.hex_84.hex_bb.Thm_UpperTheory_Reformulated_B_Uc13_mul_mem_intA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.OrdLift
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.OrdLift
theorem _root_.solution {x y : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E} (hx : x ∈ GlobalTheory.PlaceComp.intA F E)
    (hy : y ∈ GlobalTheory.PlaceComp.intA F E) : x * y ∈ GlobalTheory.PlaceComp.intA F E :=
  by apply _root_.UpperTheory.Reformulated.B.Uc13.mul_mem_intA <;> assumption
end GlobalTheory.OrdLift
