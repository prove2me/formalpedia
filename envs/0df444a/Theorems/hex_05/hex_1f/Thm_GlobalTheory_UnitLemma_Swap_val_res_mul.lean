-- Prove2me | Theorems.hex_05.hex_1f.Thm_GlobalTheory_UnitLemma_Swap_val_res_mul
-- name    : GlobalTheory.UnitLemma.Swap.val_res_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:16:23.735118+00:00
-- url     : https://prove2.me/theorems/051fa10e-5863-58dd-8d5f-9f492575472c
-- title:
--   Swap: val res mul
-- statement:
--   The Swap construction uses the val res mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgebraProductIdentity.lean#L910-L934
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgebraProductIdentity.lean#L910-L934

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}

theorem GlobalTheory.UnitLemma.Swap.val_res_mul (p₁ q₁ p₂ q₂ : K.E[X]) (hp₁ : p₁.Monic) (hq₁ : q₁.Monic) (hp₂ : p₂.Monic) (hq₂ : q₂.Monic)
    (hc : IsCoprime (p₁ * q₁) (p₂ * q₂)) : val K.O (resultant (p₁ * q₁) (p₂ * q₂)) =
      val K.O (resultant p₁ p₂) + val K.O (resultant p₁ q₂) +
        (val K.O (resultant q₁ p₂) + val K.O (resultant q₁ q₂)) := by sorry
