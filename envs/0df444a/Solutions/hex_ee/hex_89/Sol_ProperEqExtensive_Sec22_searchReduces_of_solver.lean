-- Prove2me | solution 1 for ProperEqExtensive.Sec22.searchReduces_of_solver
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:35:11.883163+00:00
-- url     : https://prove2.me/submissions/f108711e-adde-47cb-a166-821c6ddb0aad

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_cf.hex_b9.Thm_CookPvsNP_polyTimeComputable_pairFst
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_4d.hex_6c.Thm_CookPvsNP_drop_polyTime

namespace ProperEqExtensive.SRS

open ProperEqExtensive

theorem main (R R' : SearchProblem) (S : List Bool → List Bool)
    (hS : CookPvsNP.PolyTimeComputable S) (hsol : ∀ c, S c ∈ R c) : SearchReduces R R' := by
  obtain ⟨g, hg, hgspec⟩ := CookPvsNP.polyTimeComputable_pairFst Bool Bool
  have hid : CookPvsNP.PolyTimeComputable (fun w : List Bool => w) := by
    simpa using CookPvsNP.drop_polyTime (A := Bool) 0
  refine ⟨fun w => w, S ∘ g, hid, CookPvsNP.polyTimeComputable_comp g S hg hS, fun c y _ => ?_⟩
  show S (g (pairCode c y)) ∈ R c
  rw [show g (pairCode c y) = c from hgspec c y]
  exact hsol c

end ProperEqExtensive.SRS

open ProperEqExtensive in
theorem solution (R R' : SearchProblem) (S : List Bool → List Bool)
    (hS : CookPvsNP.PolyTimeComputable S) (hsol : ∀ c, S c ∈ R c) : SearchReduces R R' :=
  ProperEqExtensive.SRS.main R R' S hS hsol
