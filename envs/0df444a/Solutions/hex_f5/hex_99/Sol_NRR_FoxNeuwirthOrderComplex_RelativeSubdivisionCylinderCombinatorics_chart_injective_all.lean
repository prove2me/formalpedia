-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.chart_injective_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:40:24.694636+00:00
-- url     : https://prove2.me/submissions/5598fe2b-970c-48bf-b00b-2d210e04e94b

import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
import Theorems.hex_f9.hex_a4.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_chart_lower_injective
import Theorems.hex_4b.hex_c9.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_chart_upper_injective
import Theorems.hex_1a.hex_fa.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_chart_side_injective

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
theorem _root_.solution :
    ∀ (d : Nat) (q : Cell d), Function.Injective (chart d q)
  | 0, Sum.inl _ => chart_lower_injective 0
  | 0, Sum.inr pi => chart_upper_injective 0 pi
  | d + 1, Sum.inl _ => chart_lower_injective (d + 1)
  | d + 1, Sum.inr (Sum.inl pi) => chart_upper_injective (d + 1) pi
  | d + 1, Sum.inr (Sum.inr (k, q)) =>
      chart_side_injective d k q (solution d q)
end NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
