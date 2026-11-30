-- Prove2me | Theorems.hex_40.hex_1f.Thm_D1Bound5_PairLightPrepared21_sieve_eq
-- name    : D1Bound5.PairLightPrepared21.sieve_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:06:19.29199+00:00
-- url     : https://prove2.me/theorems/401ff396-aa08-4ec2-8c95-89159ee04c67
-- title:
--   Pair Light Prepared21 — sieve eq
-- statement:
--   Auxiliary result `PairLightPrepared21.sieve_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly21.lean, lines 10-11, SHA-256 d0ca2f84556f020d1c9db6187a48573f87857819e7c7ebd49a60cf1ab9e33cae. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_27.hex_a5.Def_D1Bound5_SmallPairLightData21Sieve_Definitions
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions

section
namespace D1Bound5.PairLightPrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightPrepared21.sieve_eq : sieve = smallPairSieve_1_1 := by sorry

















end D1Bound5.PairLightPrepared21
end
