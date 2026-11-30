-- Prove2me | solution 1 for GlobalTheory.eq_smul_of_mem_annihilator_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:40:16.514049+00:00
-- url     : https://prove2.me/submissions/0376d521-a31d-49e5-9102-8499201839c5

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_19.hex_1c.Thm_GlobalTheory_smul_eq_smul_of_mem_annihilator_ker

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
theorem _root_.solution {ε : A →ₐ[R] R} {e Λ : A}
    (he : e ∈ (RingHom.ker ε).annihilator) (he1 : ε e = 1)
    (hΛ : Λ ∈ (RingHom.ker ε).annihilator) : Λ = ε Λ • e := by
  rw [← smul_eq_smul_of_mem_annihilator_ker he hΛ, he1, one_smul]
end GlobalTheory
