-- Prove2me | Theorems.hex_23.hex_4e.Thm_GlobalTheory_IsCoaction_invariant_iff_forall_ker
-- name    : GlobalTheory.IsCoaction.invariant_iff_forall_ker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:56:30.486032+00:00
-- url     : https://prove2.me/theorems/234e20d7-d558-5bc8-bcf9-e269630d73c7
-- title:
--   Is Coaction: invariant iff forall ker
-- statement:
--   The Is Coaction construction uses the invariant iff forall ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L264-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L264-L270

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

theorem GlobalTheory.IsCoaction.invariant_iff_forall_ker {ρ : M →ₗ[R] M ⊗[R] H} (h : IsCoaction ρ) {m : M} :
    ρ m = m ⊗ₜ 1 ↔
      ∀ w ∈ RingHom.ker (counitAlgHom R (CartierDual R H)), dualContraction ρ w m = 0 := by sorry
