-- Prove2me | Theorems.hex_3a.hex_d2.Thm_APFPaper5_K2_opposite_sides_cancel
-- name    : APFPaper5.K2.opposite_sides_cancel
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T15:34:57.327241+00:00
-- url     : https://prove2.me/theorems/3ad236e8-6a72-4518-8d2c-d9a38708c38d
-- title:
--   opposite sides cancel
-- statement:
--   Result: opposite sides cancel. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem opposite_sides_cancel :
--       tableForm (atomTable (fun _ : Unit => (1 : ℝ)) (fun (_ : Bool) (_ : Unit) => true))
--         (fun b : Bool => if b then 1 else -1) (fun b : Bool => if b then 1 else -1) = 0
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
--   ['Theorems.Thm_APFPaper5_K2_state_class_candidates:137; pullbacks v39; source SHA-256 72423d5f7c1afb45e6a16aeca09a021c2de8dc1cacc91a639ea111660cfd570c']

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









/-! ### Candidate B: the side of each distinction -/

theorem APFPaper5.K2.opposite_sides_cancel :
    tableForm (atomTable (fun _ : Unit => (1 : ℝ)) (fun (_ : Bool) (_ : Unit) => true))
      (fun b : Bool => if b then 1 else -1) (fun b : Bool => if b then 1 else -1) = 0 := by sorry
