-- Prove2me | Theorems.hex_0d.hex_93.Thm_GlobalTheory_KZ_Cmp_gSum_mul_gSum_inv_prim
-- name    : GlobalTheory.KZ.Cmp.gSum_mul_gSum_inv_prim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:48:03.99372+00:00
-- url     : https://prove2.me/theorems/0d9376da-37c0-59ab-96bb-7c0d779d28ec
-- title:
--   Cmp: g Sum mul g Sum inv prim
-- statement:
--   The Cmp construction uses the g Sum mul g Sum inv prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussSumModPrimePowerMulInvEqPrimePow.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussSumModPrimePowerMulInvEqPrimePow.lean#L26-L45

import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_98.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussSumMulGaussSumInvPrim
import Definitions.hex_b7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussSumModPrimePowerMulInvEqPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Cmp

theorem GlobalTheory.KZ.Cmp.gSum_mul_gSum_inv_prim : ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (z : Qbar l)
    (ψ : DirichletCharacter (Qbar l) (l ^ m)), IsPrimitiveRoot z (l ^ m) → ψ.IsPrimitive →
    gSum m z ψ * gSum m z⁻¹ ψ⁻¹ = (l : Qbar l) ^ m := by sorry
