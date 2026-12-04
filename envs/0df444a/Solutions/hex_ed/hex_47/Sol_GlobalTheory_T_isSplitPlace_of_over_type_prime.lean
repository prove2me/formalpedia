-- Prove2me | solution 1 for GlobalTheory.T.isSplitPlace_of_over_type_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:41:34.998234+00:00
-- url     : https://prove2.me/submissions/921f7930-7032-4d90-a8e6-066590a61913

import Mathlib
import Definitions.hex_70.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlaceOfOverTypePrime
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_6b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlaceOfOverTypePrimeStatement
import Theorems.hex_d1.hex_ab.Thm_GlobalTheory_TypeSplit_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (k : Fin 2), ∀ w ∈ placesOver D.host.E (D.host.g k), IsSplitPl D.host w := by
  first | exact @GlobalTheory.TypeSplit.main | exact GlobalTheory.TypeSplit.main | (intros; apply GlobalTheory.TypeSplit.main <;> assumption)
end _root_.GlobalTheory.T
