-- Prove2me | solution 1 for NRR.AffinePositiveRayBoundary.VertexMap.deviation_eq_zero_iff_exists_lineSimplexPoint_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:33:26.22319+00:00
-- url     : https://prove2.me/submissions/09ffba7e-c805-4a86-aff8-d2e2298f2a53

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open NRR.AffinePositiveRayBoundary
variable {p : Nat}
open NRR.AffinePositiveRayBoundary.VertexMap
namespace NRR.AffinePositiveRayBoundary.VertexMap
theorem _root_.solution
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (w₀ w₁ : StandardSimplex p)
    (hw₀ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₀) q = 0) :
    (∀ q : Fin (p - 1), deviation hp (affineValue V w₁) q = 0) ↔
      ∃ t : Real, ∃ ht : LineFeasible hp V w₀ t,
        w₁ = lineSimplexPoint hp V w₀ t ht := by
  constructor
  · intro hw₁
    exact exists_lineSimplexPoint_eq_of_deviation_eq_zero
      hp V hregular w₀ w₁ hw₀ hw₁
  · rintro ⟨t, ht, rfl⟩ q
    exact lineSimplexPoint_deviation_eq_zero hp V w₀ hw₀ t ht q
end NRR.AffinePositiveRayBoundary.VertexMap
