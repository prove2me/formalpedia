-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.resI_oToS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:19:57.414612+00:00
-- url     : https://prove2.me/submissions/4ffcf881-99d1-4262-a932-a5b4ad9eec0d

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameInvariantLevelAction
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F}
namespace GlobalTheory.GeoActCompare
theorem _root_.solution (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) (a : 𝓞 E) :
    resI F I hI (oToS F E a) = Ideal.Quotient.mk I a := by
  unfold resI
  rw [RingHom.comp_apply]
  show (RingEquiv.ofBijective (cmpS F I) _).symm _ = _
  rw [RingEquiv.symm_apply_eq]
  rfl
end GlobalTheory.GeoActCompare
