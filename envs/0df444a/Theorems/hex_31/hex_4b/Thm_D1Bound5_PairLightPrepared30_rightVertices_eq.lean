-- Prove2me | Theorems.hex_31.hex_4b.Thm_D1Bound5_PairLightPrepared30_rightVertices_eq
-- name    : D1Bound5.PairLightPrepared30.rightVertices_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:13:36.60502+00:00
-- url     : https://prove2.me/theorems/314b2bff-3cf9-4f9b-af1e-5d1dcb7a6d7d
-- title:
--   Pair Light Prepared30 — right Vertices eq
-- statement:
--   Auxiliary result `PairLightPrepared30.rightVertices_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly30.lean, lines 31-33, SHA-256 d3e271a46210b697f08a25cf096f1dd3e031fd5faa932a54c831d00cc7dbd661. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_11.hex_23.Def_D1Bound5_PairLightArithmeticBridge_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_17.hex_51.Def_D1Bound5_SmallPairGraphInputs30_Definitions_003
import Definitions.hex_8e.hex_04.Def_D1Bound5_SmallPairGraphInputs30_Definitions_004
import Definitions.hex_23.hex_41.Def_D1Bound5_SmallPairLightData30RightVertices_Definitions

section
namespace D1Bound5.PairLightPrepared30
set_option maxRecDepth 100000
set_option maxHeartbeats 0











theorem _root_.D1Bound5.PairLightPrepared30.rightVertices_eq :
    rightVertices = (pairSplitByMask smallPairLarge_30 PairGraphPrepared30.colors).2.map pairLightCoordinates := by sorry







end D1Bound5.PairLightPrepared30
end
