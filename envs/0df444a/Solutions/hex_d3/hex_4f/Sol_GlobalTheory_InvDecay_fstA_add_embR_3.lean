-- Prove2me | solution 3 for GlobalTheory.InvDecay.fstA_add_embR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:28:39.477527+00:00
-- url     : https://prove2.me/submissions/8f8d086d-95d6-4f4c-936a-2af56ee98f35

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.InvDecay
variable {F : Type} [Field F] [NumberField F]
theorem solution {N : ℕ} (x : Fin N → AF F) (t : Fin N → mixedEmbedding.mixedSpace F) (l : Fin N) :
    fstA F ((x + embR t) l) = fstA F (x l) + (eM F).symm (t l) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fstA; try unfold embR; try unfold symm; first | rfl | omega | ring | norm_num | simp_all | grind)
