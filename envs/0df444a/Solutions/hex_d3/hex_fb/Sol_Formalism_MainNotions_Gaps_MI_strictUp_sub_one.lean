-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.MI.strictUp_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:51:51.747384+00:00
-- url     : https://prove2.me/submissions/b77988b1-9e14-48bc-85bf-cead09face9b

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable {F : Type} [CommRing F] {k : ℕ}
namespace Formalism.MainNotions.Gaps.MI
theorem _root_.solution {A : Matrix (Fin k) (Fin k) F} (hA : IsUnitri A) :
    StrictUp 1 (A - 1) := by
  intro i j hij
  rw [Matrix.sub_apply]
  rcases Nat.lt_or_ge j.val i.val with h | h
  · have h' : j < i := h
    rw [hA.1 i j h', Matrix.one_apply_ne (ne_of_gt h'), sub_zero]
  · have h' : i = j := Fin.ext (by omega)
    subst h'
    rw [hA.2 i, Matrix.one_apply_eq, sub_self]
end Formalism.MainNotions.Gaps.MI
