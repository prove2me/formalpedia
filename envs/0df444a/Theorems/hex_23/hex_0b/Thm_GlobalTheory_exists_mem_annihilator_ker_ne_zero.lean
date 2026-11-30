-- Prove2me | Theorems.hex_23.hex_0b.Thm_GlobalTheory_exists_mem_annihilator_ker_ne_zero
-- name    : GlobalTheory.exists_mem_annihilator_ker_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:47:46.47655+00:00
-- url     : https://prove2.me/theorems/230b2ad7-3fb3-5c8e-a045-b1b925a7c1a7
-- title:
--   Global Theory: exists mem annihilator ker ne zero
-- statement:
--   The Global Theory construction uses the exists mem annihilator ker ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L452-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L452-L464

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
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
variable {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]
  (K : Type*) [Field K] [IsDomain R] [Algebra R K] [IsFractionRing R K]
  [Module.IsTorsionFree R D] [Algebra.FormallyUnramified K (K ⊗[R] D)]
  [Algebra.EssFiniteType K (K ⊗[R] D)]
open nonZeroDivisors
include K

theorem GlobalTheory.exists_mem_annihilator_ker_ne_zero (ε : D →ₐ[R] R) :
    ∃ Λ ∈ (RingHom.ker ε).annihilator, ε Λ ≠ 0 := by sorry
