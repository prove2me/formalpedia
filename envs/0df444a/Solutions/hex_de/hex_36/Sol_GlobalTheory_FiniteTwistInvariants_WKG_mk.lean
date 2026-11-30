-- Prove2me | solution 1 for GlobalTheory.FiniteTwistInvariants.WKG_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:57:33.082182+00:00
-- url     : https://prove2.me/submissions/1c104317-aad4-4a57-8ca1-4a6d72c5c7e8

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_32.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthInvariantsLtTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.FiniteTwistInvariants
variable {O : Type} [CommRing O] [IsDomain O]
namespace GlobalTheory.FiniteTwistInvariants
theorem _root_.solution {Γ : Type} [Group Γ] {r : ℕ} (M : Γ →* Matrix (Fin r) (Fin r) O) (g : Γ) (x : Fin r → FractionRing O) :
    WKG M g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (((M g).map (algebraMap O (FractionRing O))).mulVec x) := rfl
end GlobalTheory.FiniteTwistInvariants
