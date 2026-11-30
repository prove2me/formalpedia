-- Prove2me | solution 1 for GlobalTheory.T.exists_normOne_scalar_avoiding_matrix_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:22.550469+00:00
-- url     : https://prove2.me/submissions/008bf8f8-b365-4bec-8183-7970708b5428

import Mathlib
import Definitions.hex_2f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneScalarAvoidingMatrixEigenvalues
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_45.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneScalarAvoidingMatrixEigenvaluesStatement
import Theorems.hex_91.hex_3b.Thm_GlobalTheory_NormOneScalar_exists_norm_one_det_ne_zero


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (n : ℕ) (γ : Matrix (Fin n) (Fin n) D.host.E), ∃ z : D.host.E, z * D.host.conj z = 1 ∧ z ≠ 1 ∧ (1 - z • γ).det ≠ 0 := by
  first | exact @GlobalTheory.NormOneScalar.exists_norm_one_det_ne_zero | exact GlobalTheory.NormOneScalar.exists_norm_one_det_ne_zero | (intros; apply GlobalTheory.NormOneScalar.exists_norm_one_det_ne_zero <;> assumption)
end _root_.GlobalTheory.T
