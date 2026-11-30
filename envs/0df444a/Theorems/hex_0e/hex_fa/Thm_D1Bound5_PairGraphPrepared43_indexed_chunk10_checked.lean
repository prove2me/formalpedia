-- Prove2me | Theorems.hex_0e.hex_fa.Thm_D1Bound5_PairGraphPrepared43_indexed_chunk10_checked
-- name    : D1Bound5.PairGraphPrepared43.indexed_chunk10_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:44:56.849626+00:00
-- url     : https://prove2.me/theorems/0efa8149-d28d-4cad-a9cc-251c9eff079e
-- title:
--   Indexed mutation-closure certificate for prepared pair 43
-- statement:
--   For prepared pair 43, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both mutation signs use the complete original destination vertex list.
-- source:
--   D1Bound5/SmallPairGraphClosure43Chunk10.lean, lines 9-14, SHA-256 42e553b0006277fe9cb2f4269b440755d661b71220914d01a5acd34749fe4255. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_7c.hex_dc.Def_D1Bound5_PairClosureIndexedChunks_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_cc.hex_8c.Def_D1Bound5_SmallPairGraphInputs43_Definitions_001
import Definitions.hex_5a.hex_3b.Def_D1Bound5_SmallPairGraphInputs43_Definitions_002
import Definitions.hex_76.hex_8c.Def_D1Bound5_SmallPairGraphWitnessData43_Definitions_001
import Definitions.hex_a9.hex_c8.Def_D1Bound5_SmallPairGraphWitnessData43_Definitions_003

section
namespace D1Bound5.PairGraphPrepared43
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairGraphPrepared43.indexed_chunk10_checked :
    pairIndexedWitnessesPrefixBool smallPairA_43 smallPairB_43 anchorRoot
      (10^1100) smallPairClosure_43 64
      (witnesses.drop 640) (destinations.drop 640) = true := by sorry

end D1Bound5.PairGraphPrepared43
end
