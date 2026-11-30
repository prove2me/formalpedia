-- Prove2me | Theorems.hex_1f.hex_f2.Thm_D1Bound5_PairGraphPrepared29_indexed_checked
-- name    : D1Bound5.PairGraphPrepared29.indexed_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:20:35.776962+00:00
-- url     : https://prove2.me/theorems/1ff2636a-f523-4562-a781-39ca89de431b
-- title:
--   Pair Graph Prepared29 — indexed checked
-- statement:
--   Auxiliary result `PairGraphPrepared29.indexed_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure29.lean, lines 21-102, SHA-256 a02d88faf9018c992ccf9ce71905532ce94578632d12e96ecd5c414abb4d62fc. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_10.hex_7c.Def_D1Bound5_SmallPairGraphInputs29_Definitions_001
import Definitions.hex_b2.hex_16.Def_D1Bound5_SmallPairGraphInputs29_Definitions_002
import Definitions.hex_b8.hex_9c.Def_D1Bound5_SmallPairGraphWitnessData29_Definitions_001
import Definitions.hex_ba.hex_70.Def_D1Bound5_SmallPairGraphWitnessData29_Definitions_003

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared29

theorem _root_.D1Bound5.PairGraphPrepared29.indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_29 smallPairB_29 anchorRoot
      (10^1100) smallPairClosure_29 witnesses destinations = true := by sorry



end D1Bound5
end
