-- Prove2me | Theorems.hex_07.hex_2e.Thm_GlobalTheory_prod_mk_zero_mem_annihilator_ker_iff
-- name    : GlobalTheory.prod_mk_zero_mem_annihilator_ker_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:45:39.080069+00:00
-- url     : https://prove2.me/theorems/072e838c-4cb1-4e20-bd68-19bb09190c0a
-- title:
--   Global Theory: prod mk zero mem annihilator ker iff
-- statement:
--   The Global Theory construction uses the prod mk zero mem annihilator ker iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L221-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L221-L224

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
variable {R : Type*} [CommRing R]
variable {D D' : Type*} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']

theorem GlobalTheory.prod_mk_zero_mem_annihilator_ker_iff {ε : D →ₐ[R] R} {Λ : D} :
    ((Λ, 0) : D × D') ∈ (RingHom.ker (ε.comp (AlgHom.fst R D D'))).annihilator ↔
      Λ ∈ (RingHom.ker ε).annihilator := by sorry
