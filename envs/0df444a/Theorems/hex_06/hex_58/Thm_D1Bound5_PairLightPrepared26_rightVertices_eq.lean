-- Prove2me | Theorems.hex_06.hex_58.Thm_D1Bound5_PairLightPrepared26_rightVertices_eq
-- name    : D1Bound5.PairLightPrepared26.rightVertices_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:15:57.921544+00:00
-- url     : https://prove2.me/theorems/0658ea0e-de91-4d90-b795-6747792df81d
-- title:
--   Pair Light Prepared26 — right Vertices eq
-- statement:
--   Auxiliary result `PairLightPrepared26.rightVertices_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly26.lean, lines 34-36, SHA-256 9d96afc74fd9d232ca974725450b1fcadaee3e9cc9c912d500a5ef6761bcba9c. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_bc.hex_d3.Def_D1Bound5_SmallPairGraphInputs26_Definitions_003
import Definitions.hex_49.hex_cc.Def_D1Bound5_SmallPairGraphInputs26_Definitions_004
import Definitions.hex_a4.hex_f5.Def_D1Bound5_SmallPairLightData26_Definitions_008

section
namespace D1Bound5.PairLightPrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0











theorem _root_.D1Bound5.PairLightPrepared26.rightVertices_eq :
    rightVertices = (pairSplitByMask smallPairLarge_26 PairGraphPrepared26.colors).2.map pairLightCoordinates := by sorry







end D1Bound5.PairLightPrepared26
end
