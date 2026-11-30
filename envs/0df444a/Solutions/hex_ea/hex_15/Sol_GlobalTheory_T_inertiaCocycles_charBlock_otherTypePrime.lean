-- Prove2me | solution 1 for GlobalTheory.T.inertiaCocycles_charBlock_otherTypePrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:52:11.085586+00:00
-- url     : https://prove2.me/submissions/74bd6752-190f-4b89-a510-bcf0e1ef0927

import Mathlib
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCocyclesCharBlockOtherTypePrime
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCocyclesCharBlockOtherTypePrimeStatement
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_Cut_PolyInertia_main
import Theorems.hex_8d.hex_1b.Thm_GlobalTheory_CycUnram_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i)) (S : IdempotentChoiceData D.nd i), GoodR D.nd i r → GoodCongruenceObjects D.nd r ρ π S → π ∈ Xs → ∀ v ∈ D.nd.S i, PolyAt i r Xs π v → ∀ c : Fin D.R.t, resIne i (cocChi i r S Xs c) v = ⊥ := by
  first | exact @GlobalTheory.Cut.PolyInertia.main | exact GlobalTheory.Cut.PolyInertia.main | (intros; apply GlobalTheory.Cut.PolyInertia.main <;> assumption)
end _root_.GlobalTheory.T
