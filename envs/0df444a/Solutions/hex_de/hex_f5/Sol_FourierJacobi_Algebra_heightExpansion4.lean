-- Prove2me | solution 1 for FourierJacobi.Algebra.heightExpansion4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:09:35.574307+00:00
-- url     : https://prove2.me/submissions/4b055b90-cc61-499b-8775-e70698c3bbb2

import Definitions.hex_ee.hex_35.Def_FourierJacobi_Algebra_RegionSum
import Definitions.hex_a7.hex_74.Def_FourierJacobi_Algebra_EulerFactors
import Definitions.hex_00.hex_80.Def_FourierJacobi_Algebra_WeylData

set_option autoImplicit false
open FourierJacobi
open FourierJacobi.Algebra
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace FourierJacobi.Algebra
theorem _root_.solution (t a b d : K) :
    weylHeight4 t a b d = evalCoefficients d (whCoeffs4 t a b) := by
  simp only [evalCoefficients, whCoeffs4, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Fin.reduceFinMk, Fin.val_zero, Fin.val_succ]
  unfold weylHeight4 wh4_0 wh4_1 wh4_2 wh4_3 wh4_4
  norm_num
  all_goals grind only
end FourierJacobi.Algebra
