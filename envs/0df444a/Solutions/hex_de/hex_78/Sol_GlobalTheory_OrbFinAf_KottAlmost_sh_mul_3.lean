-- Prove2me | solution 3 for GlobalTheory.OrbFinAf.KottAlmost.sh_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:09:26.219396+00:00
-- url     : https://prove2.me/submissions/de2cf111-6206-4dd7-ad7d-07a5a7213666

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_d5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExpStatement
import Definitions.hex_f4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarPreservesIntegrality
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelMeanValueNonnegative
import Definitions.hex_8f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRingStatement
import Definitions.hex_24.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHomStatement
import Definitions.hex_da.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCentralizerComm
import Definitions.hex_33.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOrderCentralizerStable
import Definitions.hex_c2.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOrbitCentralizerAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf GlobalTheory.OrbFinAf.KottAlmost
variable {K A : Type} [CommRing K] [Ring A] [Algebra K A]
theorem solution (σ : A →+* Aᵐᵒᵖ) (a b : A) : (σ (a * b)).unop = (σ b).unop * (σ a).unop := by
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
  | (try unfold unop; first | rfl | ring | abel | norm_num | simp_all | grind)
