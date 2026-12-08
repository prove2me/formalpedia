-- Prove2me | solution 1 for GlobalTheory.T.heckeChar_unramified_place_of_unramified_one_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:01:32.38847+00:00
-- url     : https://prove2.me/submissions/0cb24787-498b-4550-aee4-be9f5c84b7ab

import Mathlib
import Definitions.hex_6a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedPlaceOfUnramifiedOnePrime
import Mathlib
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_1b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedPlaceOfUnramifiedOnePrimeStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_02.hex_44.Thm_GlobalTheory_UnramFromOnePrime_unramAt_of_unrAt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ν : (AE D)ˣ →* Circle), IsHeckeChar D ν → ResEta D ν 0 →
    ∀ (v : HeightOneSpectrum (𝓞 D.host.F)) (ε : AF D.host.F), IsPlaceIdem D v ε →
    ∀ w : HeightOneSpectrum (𝓞 D.host.E), w.under (𝓞 D.host.F) = v → GlobalTheory.LFun.UnrAt ν w → GlobalTheory.WeilParts.UnramAt ε ν := by
  first | exact @GlobalTheory.UnramFromOnePrime.unramAt_of_unrAt_one | exact GlobalTheory.UnramFromOnePrime.unramAt_of_unrAt_one | (intros; apply GlobalTheory.UnramFromOnePrime.unramAt_of_unrAt_one <;> assumption)
end _root_.GlobalTheory.T
