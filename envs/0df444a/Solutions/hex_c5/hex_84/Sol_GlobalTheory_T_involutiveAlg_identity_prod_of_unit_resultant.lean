-- Prove2me | solution 1 for GlobalTheory.T.involutiveAlg_identity_prod_of_unit_resultant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:00:55.961264+00:00
-- url     : https://prove2.me/submissions/7fc3003c-a3ae-43f1-a0d8-8176915649d1

import Mathlib
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultant
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_b7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultantStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_2c.hex_dd.Thm_GlobalTheory_UnitLemma_ProdId_identity_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : UQ) (B₁ B₂ C₁ C₂ : InvAlg K), ((B₁.P * B₂.P) * (C₁.P * C₂.P)).Separable → IsIntegral K.O B₁.g → IsIntegral K.O B₂.g → IsIntegral K.O C₁.g → IsIntegral K.O C₂.g → val K.O (resultant (B₁.P * B₂.P) (C₁.P * C₂.P)) = 0 → InvAlg.Identity B₁ B₂ → InvAlg.Identity C₁ C₂ → InvAlg.Identity (B₁.prod C₁) (B₂.prod C₂) := by
  first | exact @GlobalTheory.UnitLemma.ProdId.identity_prod | exact GlobalTheory.UnitLemma.ProdId.identity_prod | (intros; apply GlobalTheory.UnitLemma.ProdId.identity_prod <;> assumption)
end _root_.GlobalTheory.T
