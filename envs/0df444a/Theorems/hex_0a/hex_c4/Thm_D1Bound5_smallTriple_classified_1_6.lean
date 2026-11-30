-- Prove2me | Theorems.hex_0a.hex_c4.Thm_D1Bound5_smallTriple_classified_1_6
-- name    : D1Bound5.smallTriple_classified_1_6
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:18:37.329076+00:00
-- url     : https://prove2.me/theorems/0ac4224d-9ba7-4694-b862-7eeb199aeb15
-- title:
--   Small Triple classified 1 6
-- statement:
--   Auxiliary result `smallTriple_classified_1_6` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallTripleData.lean, lines 291-299, SHA-256 d79644481c842f2a40b2f5554666f54fa185f12915c38d31e4f1b24ec16844da. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_59.hex_49.Def_D1Bound5_IsD1Tuple
import Definitions.hex_af.hex_20.Def_D1Bound5_SmallTripleCheck_Definitions
import Definitions.hex_36.hex_bc.Def_D1Bound5_SmallTripleData_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
















































































theorem _root_.D1Bound5.smallTriple_classified_1_6
    (t : Fin 3 → QuadInt 1 6) (ht : IsD1Tuple t)
    (hnorm : ∀ i, (t i).norm ≤ 8) :
    tripleCoordinates (t 0) (t 1) (t 2) ∈ smallTripleTable 1 6 := by sorry











end D1Bound5
end
