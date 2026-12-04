-- Prove2me | Theorems.hex_47.hex_60.Thm_GlobalTheory_BSP_bijective_of_bijective_baseChange_quotient
-- name    : GlobalTheory.BSP.bijective_of_bijective_baseChange_quotient
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:29:46.508342+00:00
-- url     : https://prove2.me/theorems/4760bc90-7ad7-548c-8533-a805968dc760
-- title:
--   BSP: bijective of bijective base Change quotient
-- statement:
--   The BSP construction uses the bijective of bijective base Change quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveOfBijectiveBaseChangeQuotientJacobson.lean#L33-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveOfBijectiveBaseChangeQuotientJacobson.lean#L33-L71

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_6e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfBijectiveBaseChangeQuotientJacobson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.BSP
open TensorProduct

theorem GlobalTheory.BSP.bijective_of_bijective_baseChange_quotient :
    ∀ (A : Type) [CommRing A] (𝔞 : Ideal A), 𝔞 ≤ Ideal.jacobson ⊥ → ∀ (P : Type) [AddCommGroup P] [Module A P] [Module.Finite A P] (P' : Type) [AddCommGroup P'] [Module A P'] [Module.Finite A P'] [Module.Projective A P'] (w : P →ₗ[A] P'), Function.Bijective (w.baseChange (A ⧸ 𝔞)) → Function.Bijective w := by sorry
