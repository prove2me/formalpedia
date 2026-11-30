-- Prove2me | Theorems.hex_43.hex_53.Thm_GlobalTheory_dualContraction_baseChange
-- name    : GlobalTheory.dualContraction_baseChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:20:14.427732+00:00
-- url     : https://prove2.me/theorems/435314e1-7c98-4adb-9104-c79b749f9427
-- title:
--   Global Theory: dual Contraction base Change
-- statement:
--   The Global Theory construction uses the dual Contraction base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L475-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L475-L485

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
open CartierDual
variable {R K H M M' : Type*} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [Module K M'] [IsScalarTower R K M']

theorem GlobalTheory.dualContraction_baseChange [AddCommMonoid H] [Module R H] {ρ : M →ₗ[R] M ⊗[R] H}
    {ρ' : M' →ₗ[K] M' ⊗[K] (K ⊗[R] H)} {j : M →ₗ[R] M'}
    (hj : ∀ m, AlgebraTensorModule.cancelBaseChange R K K M' H (ρ' (j m)) = j.rTensor H (ρ m))
    (w : CartierDual R H) (m : M) :
    dualContraction ρ' (baseChangeLinear R K H (1 ⊗ₜ w)) (j m) = j (dualContraction ρ w m) := by sorry
