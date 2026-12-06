-- Prove2me | solution 2 for GlobalTheory.T.localOrderCompletion_surjective_from_integralAdeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:53:25.892998+00:00
-- url     : https://prove2.me/submissions/e786cc61-6733-4a05-a0d9-5b32ff7749cf

import Mathlib
import Definitions.hex_42.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderCompletionSurjectiveFromIntegralAdeles
import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_f5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderCompletionSurjectiveFromIntegralAdelesStatement
import Theorems.hex_78.hex_db.Thm_GlobalTheory_OrdLift_ordAt_lift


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (a : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v ⊗[F] E), a ∈ GlobalTheory.PlaceComp.ordAt E v → ∃ t ∈ GlobalTheory.PlaceComp.intA F E, GlobalTheory.PlaceComp.evF E v t = a := by
  first | exact @GlobalTheory.OrdLift.ordAt_lift | exact GlobalTheory.OrdLift.ordAt_lift | (intros; apply GlobalTheory.OrdLift.ordAt_lift <;> assumption)
end _root_.GlobalTheory.T
