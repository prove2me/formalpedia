-- Prove2me | solution 1 for GlobalTheory.NormSum.Minor.det_submatrix_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:01:47.568355+00:00
-- url     : https://prove2.me/submissions/c6105c1a-f914-458e-a68f-d71821df8242

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_62.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinear
import Theorems.hex_f4.hex_72.Thm_GlobalTheory_NormSum_Minor_toIncr_bijective
import Theorems.hex_45.hex_f5.Thm_GlobalTheory_det_submatrix_mul_eq_sum_minors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Minor
open ReciprocityTheory.ChartRestriction.G Matrix
namespace GlobalTheory.NormSum.Minor
theorem _root_.solution {R l o : Type*} [CommRing R] {a d : ℕ}
    (A : Matrix l (Fin d) R) (B : Matrix (Fin d) o R) (r : Fin a → l) (c : Fin a → o) :
    ((A * B).submatrix r c).det = ∑ s : Incr a d, (A.submatrix r s.1).det * (B.submatrix s.1 c).det := by
  rw [GlobalTheory.det_submatrix_mul_eq_sum_minors]
  exact Fintype.sum_bijective toIncr toIncr_bijective _ _ fun S => rfl
end GlobalTheory.NormSum.Minor
