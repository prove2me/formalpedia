-- Prove2me | solution 2 for GlobalTheory.ConjAtPlace.cont_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:46:27.522066+00:00
-- url     : https://prove2.me/submissions/5c1eb6a1-877b-4628-a400-8e6a5ca1bb2d

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_9a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertOfUnramifiedIsometricInvolution
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Theorems.hex_83.hex_51.Thm_GlobalTheory_InertCompletion_continuous_of_valued_eq
import Theorems.hex_7a.hex_5f.Thm_GlobalTheory_Mem_Chr_continuous_of_valued_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjAtPlace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ConjAtPlace
theorem _root_.solution {w : HeightOneSpectrum (𝓞 E)} (s : w.adicCompletion E →+* w.adicCompletion E)
    (hv : ∀ x, Valued.v (s x) = Valued.v x) : Continuous s :=
  GlobalTheory.Mem.Chr.continuous_of_valued_eq (HeightOneSpectrum.valuedAdicCompletion_surjective E w) s hv
end GlobalTheory.ConjAtPlace
