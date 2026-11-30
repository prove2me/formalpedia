-- Prove2me | Theorems.hex_45.hex_aa.Thm_D1Bound5_PairGraphPrepared40_indexed_checked
-- name    : D1Bound5.PairGraphPrepared40.indexed_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:32:51.819996+00:00
-- url     : https://prove2.me/theorems/45aa5c58-de0b-4dbc-8d34-a74bde4a76ce
-- title:
--   Pair Graph Prepared40 — indexed checked
-- statement:
--   Auxiliary result `PairGraphPrepared40.indexed_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure40.lean, lines 15-72, SHA-256 011ef435ec747fb28ab334ae19fdc565fab86c68e1274439ac90eba2ffb7b196. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_9d.hex_35.Def_D1Bound5_SmallPairGraphInputs40_Definitions_001
import Definitions.hex_fd.hex_2a.Def_D1Bound5_SmallPairGraphWitnessData40_Definitions_001
import Definitions.hex_ad.hex_cf.Def_D1Bound5_SmallPairGraphWitnessData40_Definitions_003

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared40

theorem _root_.D1Bound5.PairGraphPrepared40.indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_40 smallPairB_40 anchorRoot
      (10^1100) smallPairClosure_40 witnesses destinations = true := by sorry



end D1Bound5
end
