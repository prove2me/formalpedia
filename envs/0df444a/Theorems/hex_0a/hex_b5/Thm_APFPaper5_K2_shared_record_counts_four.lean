-- Prove2me | Theorems.hex_0a.hex_b5.Thm_APFPaper5_K2_shared_record_counts_four
-- name    : APFPaper5.K2.shared_record_counts_four
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T15:45:24.58696+00:00
-- url     : https://prove2.me/theorems/0ab59b97-3d5b-4d09-8cc8-421d5166a5cc
-- title:
--   shared record counts four
-- statement:
--   Result: shared record counts four. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem shared_record_counts_four :
--       tableForm (atomTable (fun _ : Unit => (1 : ℝ)) (fun (_ : Bool) (_ : Unit) => true))
--         (fun _ => 1) (fun _ => 1) = 4
--   ```
--
--   Module context and limits: Active and signed-side classes are mathematical candidates, not adopted state readings. keptClass represents the recorded part only. Hold transformation rules retain RearrangesFamily and the stated flip assumptions; union additivity requires the explicit union rule and disjoint kept records.
--
--   Source scope parameters:
--
--   ```lean
--   universe uI uX uD uW
--   variable {ι : Type uI} {X : Type uX} {D : Type uD} {W : Type uW}
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K2_state_class_candidates:117; pullbacks v39; source SHA-256 72423d5f7c1afb45e6a16aeca09a021c2de8dc1cacc91a639ea111660cfd570c']

import Definitions.hex_f9.hex_ab.Def_APFPaper5_K2_StateClass
import Definitions.hex_8a.hex_5a.Def_APFPaper5_K2_HoldScore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper5.K1

namespace APFPaper5.K2
end APFPaper5.K2
open APFPaper5
open APFPaper5.K2
universe uI uX uD uW
variable {ι : Type uI} {X : Type uX} {D : Type uD} {W : Type uW}





/-! ### K1's table is an overlap of record lists -/





/-! ### Candidate A: the distinctions that read true, added up -/

theorem APFPaper5.K2.shared_record_counts_four :
    tableForm (atomTable (fun _ : Unit => (1 : ℝ)) (fun (_ : Bool) (_ : Unit) => true))
      (fun _ => 1) (fun _ => 1) = 4 := by sorry
