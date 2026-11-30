-- Prove2me | solution 1 for GlobalTheory.Harm.rowHighest_eq_orbitSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:44:03.681398+00:00
-- url     : https://prove2.me/submissions/c2e11cd8-367f-45a1-8f37-0c962315ff0c

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Theorems.hex_71.hex_3d.Thm_GlobalTheory_Harm_colWord_mem_orbitSpan
import Theorems.hex_5c.hex_69.Thm_GlobalTheory_Harm_rowHighest_eq_span_colWord
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_Harm_orbitSpan_le_rowHighest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix TensorProduct
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T κ : Type*} {p q n : ℕ}
variable [Fintype T] (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
variable (K : Type*)
namespace GlobalTheory.Harm
theorem _root_.solution [Field K] [CharZero K] :
    rowHighest K c c' = orbitSpan K h c c' := by
  refine le_antisymm ?_ (orbitSpan_le_rowHighest h c c')
  rw [rowHighest_eq_span_colWord h, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact colWord_mem_orbitSpan h c c' w
end GlobalTheory.Harm
