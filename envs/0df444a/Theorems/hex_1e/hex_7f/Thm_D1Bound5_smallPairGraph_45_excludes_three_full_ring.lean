-- Prove2me | Theorems.hex_1e.hex_7f.Thm_D1Bound5_smallPairGraph_45_excludes_three_full_ring
-- name    : D1Bound5.smallPairGraph_45_excludes_three_full_ring
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:36:05.555521+00:00
-- url     : https://prove2.me/theorems/1e7fde06-32c3-4a3b-967e-6a404a0edfbb
-- title:
--   Small Pair Graph 45 excludes three full ring
-- statement:
--   Complete large-extension triangle exclusion for pair-table row 45.
-- source:
--   D1Bound5/SmallPairGraphFullRing45.lean, lines 9-29, SHA-256 f7353966ff03a33532677afefb51d5078a7cffc3c8c194ec85f94901c316fc9f. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_59.hex_49.Def_D1Bound5_IsD1Tuple
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_8d.hex_ac.Def_D1Bound5_SmallPairGraphData45_Definitions_001

section
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt


theorem _root_.D1Bound5.smallPairGraph_45_excludes_three_full_ring
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (phi : K →+* ℂ)
    (e : QuadInt 1 5 ≃+* 𝓞 K) (t : Fin 3 → QuadInt 1 5)
    (ht : IsD1Tuple t)
    (hpair : ∀ i, PairExtension smallPairA_45 smallPairB_45 (t i))
    (hlarge : ∀ i, 9 ≤ (t i).norm) (hbound : ∀ i, (t i).norm ≤ 10^1100)
    (hneA : ∀ i, t i ≠ smallPairA_45) (hneB : ∀ i, t i ≠ smallPairB_45) : False := by sorry

end D1Bound5
end
