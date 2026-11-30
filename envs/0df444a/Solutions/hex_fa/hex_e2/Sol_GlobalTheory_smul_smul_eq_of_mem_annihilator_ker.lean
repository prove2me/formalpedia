-- Prove2me | solution 1 for GlobalTheory.smul_smul_eq_of_mem_annihilator_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:09:58.529766+00:00
-- url     : https://prove2.me/submissions/1d28c531-0e45-45f1-9211-54ebbec7a9ad

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_smul_smul_eq_of_forall_ker_mul_eq_zero
import Theorems.hex_b8.hex_4d.Thm_GlobalTheory_mem_annihilator_iff_forall_mul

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
variable {R : Type*} [CommRing R]
variable {D D' : Type*} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']
namespace GlobalTheory
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module R M] [Module D M]
    [IsScalarTower R D M] {ε : D →ₐ[R] R} {Λ : D} (hΛ : Λ ∈ (RingHom.ker ε).annihilator) (m : M)
    (w : D) : w • Λ • m = ε w • Λ • m :=
  smul_smul_eq_of_forall_ker_mul_eq_zero (mem_annihilator_iff_forall_mul.1 hΛ) m w
end GlobalTheory
