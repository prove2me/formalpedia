-- Prove2me | Theorems.hex_04.hex_88.Thm_D1Bound5_PairLightPrepared14_sieve_eq
-- name    : D1Bound5.PairLightPrepared14.sieve_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:49:01.657996+00:00
-- url     : https://prove2.me/theorems/048824cd-6d3d-43f0-9949-8da9a6540597
-- title:
--   Pair Light Prepared14 — sieve eq
-- statement:
--   Auxiliary result `PairLightPrepared14.sieve_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly14.lean, lines 10-11, SHA-256 8e04fa21749760833311156b742b4d2523d0772272f9c254e49d6ff74ddf3eae. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_01.hex_a6.Def_D1Bound5_SmallPairLightData14Sieve_Definitions
import Definitions.hex_46.hex_9c.Def_D1Bound5_SmallPairSieve_0_2_Definitions

section
namespace D1Bound5.PairLightPrepared14
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightPrepared14.sieve_eq : sieve = smallPairSieve_0_2 := by sorry

















end D1Bound5.PairLightPrepared14
end
