-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.sum_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:13:52.574403+00:00
-- url     : https://prove2.me/submissions/55f5c6a7-7e07-463d-a65d-179cd25addf5

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution {M : Type} [AddCommMonoid M] {k : ℕ} (f : (Fin (k + 1) → Ix p q × Ix p q) → M) :
    ∑ w, f w = ∑ c, ∑ d, ∑ w : Fin k → Ix p q × Ix p q, f (Fin.cons (c, d) w) := by
  rw [← (Fin.consEquiv fun _ => Ix p q × Ix p q).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl
end GlobalTheory.FiltrationEquivalenceRelation
