-- Prove2me | solution 1 for GlobalTheory.WeilContF.infPartF_sub_eInf_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:37:10.235775+00:00
-- url     : https://prove2.me/submissions/63ec4220-ccce-4054-be4a-e894072bc4d0

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftStandardCharacterIndefinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WeilContF
open Formalism.IndefR.DatumF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.WeilContF
theorem _root_.solution (z : AEF F E) : infPartF F E (z - eInf F • z) = 0 := by
  have e : z - eInf F • z = (1 - eInf F) • z := by rw [sub_smul, one_smul]
  rw [e, Algebra.smul_def, map_mul]
  have : infPartF F E (algebraMap (AF F) (AEF F E) (1 - eInf F)) = 0 := by
    show (fstA F (1 - eInf F)) ⊗ₜ[F] (1 : E) = 0
    have : fstA F (1 - eInf F) = 0 := by
      rw [map_sub, map_one]
      show (1 : Ainf F) - 1 = 0
      exact sub_self _
    rw [this, TensorProduct.zero_tmul]
  rw [this, zero_mul]
end GlobalTheory.WeilContF
