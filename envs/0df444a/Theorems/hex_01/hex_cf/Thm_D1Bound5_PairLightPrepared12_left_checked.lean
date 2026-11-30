-- Prove2me | Theorems.hex_01.hex_cf.Thm_D1Bound5_PairLightPrepared12_left_checked
-- name    : D1Bound5.PairLightPrepared12.left_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:31:17.461057+00:00
-- url     : https://prove2.me/theorems/01cf5f59-d12b-4296-ba70-9670cfa8a5a4
-- title:
--   Pair Light Prepared12 — left checked
-- statement:
--   Auxiliary result `PairLightPrepared12.left_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly12.lean, lines 24-29, SHA-256 f97804cda6000ca5224866d4c03f9dac3bc3dfdcf5a143f857e57e3150616c7e. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_32.hex_3e.Def_D1Bound5_SmallPairGraphInputs12_Definitions_002
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions

section
namespace D1Bound5.PairLightPrepared12
set_option maxRecDepth 100000
set_option maxHeartbeats 0









theorem _root_.D1Bound5.PairLightPrepared12.left_checked :
    pairIndependentBool smallPairSieve_0_1 (pairSplitByMask smallPairLarge_12 PairGraphPrepared12.colors).1 = true := by sorry









end D1Bound5.PairLightPrepared12
end
