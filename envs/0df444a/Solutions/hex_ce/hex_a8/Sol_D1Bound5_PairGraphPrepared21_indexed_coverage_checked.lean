-- Prove2me | solution 1 for D1Bound5.PairGraphPrepared21.indexed_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:16:17.089128+00:00
-- url     : https://prove2.me/submissions/a40241f0-e3ee-4b79-bfe8-016b7a06d6be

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
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_8a.hex_f5.Def_D1Bound5_SmallPairGraphInputs21_Definitions_001
import Definitions.hex_21.hex_b4.Def_D1Bound5_SmallPairGraphInputs21_Definitions_002
import Definitions.hex_47.hex_12.Def_D1Bound5_SmallPairGraphWitnessData21_Definitions_001
import Definitions.hex_45.hex_ed.Def_D1Bound5_SmallPairGraphWitnessData21_Definitions_002
import Definitions.hex_41.hex_f7.Def_D1Bound5_SmallPairGraphWitnessData21_Definitions_003

section
namespace D1Bound5.PairGraphPrepared21
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    decide (anchorRoot * anchorRoot = smallPairA_21 * smallPairB_21 + 1 ∧
      witnesses.map PairRootWitness.vertex = smallPairClosure_21) = true := by
  have hzip {α β : Type} (xs : List α) (ys : List β)
      (hlen : xs.length ≤ ys.length) :
      List.zipWith (fun x _ => x) xs ys = xs := by
    induction xs generalizing ys with
    | nil => rfl
    | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        exact congrArg (List.cons x) (ih ys (Nat.le_of_succ_le_succ hlen))
  apply decide_eq_true
  constructor
  · decide +kernel
  · unfold witnesses
    rw [List.map_zipWith]
    change List.zipWith (fun (z : QuadInt 1 1) (_ : QuadInt 1 1 × QuadInt 1 1) => z)
      smallPairClosure_21 rootPairs = smallPairClosure_21
    exact hzip smallPairClosure_21 rootPairs (by decide +kernel)

end D1Bound5.PairGraphPrepared21
end
