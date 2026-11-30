-- Prove2me | Theorems.hex_30.hex_70.Thm_D1Bound5_ProperCommonExtension_map_equiv
-- name    : D1Bound5.ProperCommonExtension.map_equiv
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:12:39.668658+00:00
-- url     : https://prove2.me/theorems/3070211f-5694-4336-9e19-564caeea1246
-- title:
--   Proper Common Extension — map equiv
-- statement:
--   Proper common extensions transport through an actual ring equivalence.
-- source:
--   D1Bound5/SmallExtensionSymmetry.lean, lines 43-59, SHA-256 67e063ccef711bfed6c0611c0e702166cb5f5a03a9533a5385fe57ef43b16f48. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_98.hex_91.Def_D1Bound5_SmallExtensionSymmetry_Definitions

section
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt








theorem _root_.D1Bound5.ProperCommonExtension.map_equiv
    {R S : Type*} [CommRing R] [CommRing S] [DecidableEq R] [DecidableEq S]
    (e : R ≃+* S) (A : Finset R) (z : R) (hz : ProperCommonExtension A z) :
    ProperCommonExtension (A.image e) (e z) := by sorry



















end D1Bound5
end
