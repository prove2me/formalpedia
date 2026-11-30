-- Prove2me | Theorems.hex_0c.hex_f1.Thm_D1Bound5_PairLightPrepared8_right_checked
-- name    : D1Bound5.PairLightPrepared8.right_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:30:55.05898+00:00
-- url     : https://prove2.me/theorems/0cf146b8-44fc-4347-a7cc-740edfd144aa
-- title:
--   Pair Light Prepared8 — right checked
-- statement:
--   Auxiliary result `PairLightPrepared8.right_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly8.lean, lines 42-47, SHA-256 d52afaf252d50b285bc7bbbee1674fc23b9628cd4a2d1f5b303a705f9c387c03. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Algebra.Order.Ring.Abs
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
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9a.hex_15.Def_D1Bound5_PairBipartiteCheck_Definitions
import Definitions.hex_0a.hex_95.Def_D1Bound5_SmallPairGraphInputs8_Definitions_003
import Definitions.hex_f6.hex_93.Def_D1Bound5_SmallPairGraphInputs8_Definitions_004
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions

section
namespace D1Bound5.PairLightPrepared8
set_option maxRecDepth 100000
set_option maxHeartbeats 0

















theorem _root_.D1Bound5.PairLightPrepared8.right_checked :
    pairIndependentBool smallPairSieve_0_1 (pairSplitByMask smallPairLarge_8 PairGraphPrepared8.colors).2 = true := by sorry

end D1Bound5.PairLightPrepared8
end
