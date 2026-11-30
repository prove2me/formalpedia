-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.join_insert_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:59:29.438378+00:00
-- url     : https://prove2.me/submissions/a70c2146-88aa-4a96-b740-6a34ab73eed5

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.StrNConj
variable {m g : ℕ}
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution (s : Fin m) (S : Finset (Fin m)) (I : Finset (Fin g)) :
    join (insert s S) I = insert (Fin.castAdd g s) (join S I) := by
  simp [join, Finset.map_insert, Finset.insert_union]
end GlobalTheory.TorsionForm.StrNConj
