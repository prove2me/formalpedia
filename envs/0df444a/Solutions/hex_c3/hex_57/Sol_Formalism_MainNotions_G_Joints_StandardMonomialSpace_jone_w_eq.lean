-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_w_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:21:58.032641+00:00
-- url     : https://prove2.me/submissions/c4b7fe3d-6336-4e60-8d03-ca26acc98a68

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.CovariantDegrees
variable {Fd : Type} [Field Fd] {N m k : ℕ}
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k) (l : Fin N) (a b : Fin m) :
    jone_w LL S e (l, e a) = jone_w LL S e (l, e b) := by
  classical
  have key : ∀ c : Fin m, jone_w LL S e (l, e c) = if l ∈ S then (if LL.vec l then 1 else -1) else 0 := by
    intro c
    unfold jone_w
    by_cases hl : l ∈ S
    · have h : (l, e c).1 ∈ S ∧ (l, e c).2 ∈ Set.range e := ⟨hl, c, rfl⟩
      rw [if_pos h, if_pos hl]
    · have h : ¬ ((l, e c).1 ∈ S ∧ (l, e c).2 ∈ Set.range e) := fun h => hl h.1
      rw [if_neg h, if_neg hl]
  rw [key a, key b]
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
