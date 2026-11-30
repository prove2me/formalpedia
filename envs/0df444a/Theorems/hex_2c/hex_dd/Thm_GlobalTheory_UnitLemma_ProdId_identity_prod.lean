-- Prove2me | Theorems.hex_2c.hex_dd.Thm_GlobalTheory_UnitLemma_ProdId_identity_prod
-- name    : GlobalTheory.UnitLemma.ProdId.identity_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:15:58.553576+00:00
-- url     : https://prove2.me/theorems/2cdd60bd-24f6-532d-8187-cb6618911931
-- title:
--   Prod Id: identity prod
-- statement:
--   The Prod Id construction uses the identity prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgIdentityProdOfUnitResultant.lean#L213-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgIdentityProdOfUnitResultant.lean#L213-L255

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaSelfAdjointLieOfCountLimitDescent
import Definitions.hex_35.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GramDetEqNormMulGramDetOne
import Definitions.hex_47.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesOfSeparableCharPolyStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_91.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountProdOfIdempotentSeparableStatement
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultant
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ProdId
open GlobalTheory.UnitLemma Polynomial GlobalTheory.UnitLemma.Orbit
variable {K : UQ}

theorem GlobalTheory.UnitLemma.ProdId.identity_prod : ∀ (K : UQ) (B₁ B₂ C₁ C₂ : InvAlg K), ((B₁.P * B₂.P) * (C₁.P * C₂.P)).Separable →
    IsIntegral K.O B₁.g → IsIntegral K.O B₂.g → IsIntegral K.O C₁.g → IsIntegral K.O C₂.g →
    val K.O (resultant (B₁.P * B₂.P) (C₁.P * C₂.P)) = 0 → InvAlg.Identity B₁ B₂ → InvAlg.Identity C₁ C₂ →
    InvAlg.Identity (B₁.prod C₁) (B₂.prod C₂) := by sorry
