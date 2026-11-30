-- Prove2me | Theorems.hex_00.hex_f6.Thm_GlobalTheory_Harm_mem_span_map_of_coeffForm_mem
-- name    : GlobalTheory.Harm.mem_span_map_of_coeffForm_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:29:30.52871+00:00
-- url     : https://prove2.me/theorems/00f6aceb-0009-4bcf-a492-faa977a4e215
-- title:
--   Harm: mem span map of coeff Form mem
-- statement:
--   The Harm construction uses the mem span map of coeff Form mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/RowHighestLeSpanColWordComplex.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/RowHighestLeSpanColWordComplex.lean#L51-L63

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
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
variable {F K σ : Type*} [Field F] [CommRing K] [Algebra F K]

theorem GlobalTheory.Harm.mem_span_map_of_coeffForm_mem (V : Set (MvPolynomial σ F)) {P : MvPolynomial σ K}
    (h : ∀ φ : K →ₗ[F] F, coeffForm φ P ∈ V) :
    P ∈ Submodule.span K (MvPolynomial.map (algebraMap F K) '' V) := by sorry
