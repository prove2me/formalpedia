-- Prove2me | solution 1 for GlobalTheory.AdmClasses.ClosedClass.level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:30:49.674876+00:00
-- url     : https://prove2.me/submissions/7a256703-1a4d-4569-97b0-2bb8050c289a

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Theorems.hex_c0.hex_05.Thm_GlobalTheory_AdmClasses_ClosedClass_push
import Theorems.hex_87.hex_14.Thm_GlobalTheory_AdmClasses_ClosedClass_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
variable {O G : Type} [CommRing O] [Group G]
variable {Ad : ∀ (M : Type) [AddCommGroup M] [Module O M], Representation O G M → Prop}
variable [TopologicalSpace G]
variable {M M' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  {π : Representation O G M} {π' : Representation O G M'}
namespace GlobalTheory.AdmClasses
namespace ClosedClass
theorem _root_.solution (h : ClosedClass Ad) {lam : O} {a b : ℕ} (ha : ∀ m : M, lam ^ a • m = 0)
    (hb : ∀ m : M, lam ^ b • m = 0) (z : ↥(Z1 π ⊤)) (h1 : Ad _ π)
    (h2 : Ad _ (Representation.trivial O G (O ⧸ Ideal.span {lam ^ b})))
    (h3 : Ad _ (extRep π ha z)) : Ad _ (extRep π hb z) := by
  rcases le_total a b with hab | hab
  · exact h.pull (pow_dvd_pow lam hab) hb ha LinearMap.id (fun _ _ => rfl) Function.injective_id z z
      (fun _ => rfl) h3 h2
  · exact h.push (pow_dvd_pow lam hab) ha hb LinearMap.id (fun _ _ => rfl) z z (fun _ => rfl) h3 h1
end ClosedClass
end GlobalTheory.AdmClasses
