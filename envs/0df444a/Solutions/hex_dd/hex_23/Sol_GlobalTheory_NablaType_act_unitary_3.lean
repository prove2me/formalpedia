-- Prove2me | solution 3 for GlobalTheory.NablaType.act_unitary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:59:58.939989+00:00
-- url     : https://prove2.me/submissions/e85bf1e1-61ed-49e7-aa07-12202fcb15e8

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNorm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.S GlobalTheory.DualWeyl GlobalTheory.CompactDS
open Formalism.GradedWeylDivisibility (rowAct rowDeg)
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.NablaType
variable {n : ℕ}
theorem solution (lam : DomWeight n) (u : UN n) (x : Space lam.natW) :
    act lam u.1 x = (u.1.det ^ lam.detShift) • rhoSpace lam.natW u x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold act; try unfold lam; try unfold det; first | rfl | ring | abel | norm_num | simp_all | grind)
