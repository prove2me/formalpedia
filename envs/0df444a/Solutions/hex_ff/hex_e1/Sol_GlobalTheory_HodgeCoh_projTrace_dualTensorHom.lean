-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.projTrace_dualTensorHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:22:59.551156+00:00
-- url     : https://prove2.me/submissions/16269a3e-3e16-4bc0-a1a9-579a08b52a75

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]
variable {R M}
namespace GlobalTheory.HodgeCoh
theorem _root_.solution (t : Module.Dual R M ⊗[R] M) :
    projTrace R M (dualTensorHom R M M t) = contractLeft R M t :=
  congrArg (contractLeft R M) ((dualTensorHomEquiv R M M).symm_apply_apply t)
end GlobalTheory.HodgeCoh
