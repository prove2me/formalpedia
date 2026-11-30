-- Prove2me | Theorems.hex_2d.hex_39.Thm_GlobalTheory_IsCoaction_invariant_dualContraction
-- name    : GlobalTheory.IsCoaction.invariant_dualContraction
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:57:03.437317+00:00
-- url     : https://prove2.me/theorems/2d397c9b-c7ca-42bc-b2b3-84d9e4f3998f
-- title:
--   Is Coaction: invariant dual Contraction
-- statement:
--   The Is Coaction construction uses the invariant dual Contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L272-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L272-L276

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
variable {R H M : Type*} [CommRing R] [Semiring H] [Bialgebra R H] [Module.Finite R H]
  [Module.Projective R H] [AddCommGroup M] [Module R M]

theorem GlobalTheory.IsCoaction.invariant_dualContraction {ρ : M →ₗ[R] M ⊗[R] H} (h : IsCoaction ρ)
    {Λ : CartierDual R H} (hΛ : ∀ w ∈ RingHom.ker (counitAlgHom R (CartierDual R H)), w * Λ = 0)
    (m : M) : ρ (dualContraction ρ Λ m) = dualContraction ρ Λ m ⊗ₜ 1 := by sorry
