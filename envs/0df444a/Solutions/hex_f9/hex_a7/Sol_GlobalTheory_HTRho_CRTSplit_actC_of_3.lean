-- Prove2me | solution 3 for GlobalTheory.HTRho.CRTSplit.actC_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:09.514958+00:00
-- url     : https://prove2.me/submissions/3c10499b-85e3-41c4-8c45-f3cbc5bb7af2

import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_10.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAugmentationSubspaceQuotientActionTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module GlobalTheory.HTRho GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
noncomputable section
open GlobalTheory GlobalTheory.HTRho GlobalTheory.HTRho.CRTSplit
variable {k O C V : Type*} [Field k] [Ring O] [CommRing C] [Algebra C O] [AddCommGroup V] [Module k V]
theorem solution (τ : O →+* Module.End k V) (c : C) :
    actC τ (MonoidAlgebra.of k C c) = τ (algebraMap C O c) := by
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
  | (try unfold actC; try unfold MonoidAlgebra.of; try unfold algebraMap; first | rfl | ring | abel | norm_num | simp_all | grind)
