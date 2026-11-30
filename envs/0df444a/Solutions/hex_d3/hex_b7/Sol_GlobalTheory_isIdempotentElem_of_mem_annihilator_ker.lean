-- Prove2me | solution 1 for GlobalTheory.isIdempotentElem_of_mem_annihilator_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:58:11.429074+00:00
-- url     : https://prove2.me/submissions/b5c5892e-b477-47e8-9b16-c2d7f6ede3e8

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_4d.hex_ed.Thm_GlobalTheory_mem_annihilator_ker_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
namespace GlobalTheory
theorem _root_.solution {ε : A →ₐ[R] R} {e : A}
    (he : e ∈ (RingHom.ker ε).annihilator) (he1 : ε e = 1) : IsIdempotentElem e := by
  rw [IsIdempotentElem, mem_annihilator_ker_iff.1 he, he1, one_smul]
end GlobalTheory
