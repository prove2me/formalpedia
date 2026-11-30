-- Prove2me | Theorems.hex_2c.hex_0c.Thm_GlobalTheory_UnitLemma_ProdId_finsum_prod
-- name    : GlobalTheory.UnitLemma.ProdId.finsum_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:34:32.187834+00:00
-- url     : https://prove2.me/theorems/2c0c4e24-d001-51e6-9a65-99a5b1064d02
-- title:
--   Prod Id: finsum prod
-- statement:
--   The Prod Id construction uses the finsum prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgIdentityProdOfUnitResultant.lean#L136-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgIdentityProdOfUnitResultant.lean#L136-L153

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

theorem GlobalTheory.UnitLemma.ProdId.finsum_prod (B C : InvAlg K) [Finite B.Cl] [Finite C.Cl] (F : (B.prod C).A → ℚ) (G : B.A → ℚ)
    (H : C.A → ℚ)
    (hG : ∀ (x : B.A) (u : B.Aˣ), G (x * (u * B.σ (u : B.A))) = G x)
    (hH : ∀ (x : C.A) (u : C.Aˣ), H (x * (u * C.σ (u : C.A))) = H x)
    (h : ∀ (x : B.A) (y : C.A), IsUnit x → IsUnit y → B.σ x = x → C.σ y = y →
      F ((x, y) : B.A × C.A) = G x * H y) :
    ∑ᶠ k : (B.prod C).Cl, F k.rep = (∑ᶠ k : B.Cl, G k.rep) * ∑ᶠ k : C.Cl, H k.rep := by sorry
